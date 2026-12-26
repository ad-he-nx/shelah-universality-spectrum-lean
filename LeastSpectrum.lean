module

public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Encoding
public import Mathlib.ModelTheory.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Sum

/-!
# A positive answer to Shelah’s universality spectrum problem for countable theories

Lean 4.36.0 and Mathlib v4.36.0. All the proofs are in this file.

The main declaration is `LeastSpectrum.graph_universality` at the end.
The product formula and its minimum are proved in `LeastSpectrum.Sums.theorem4`
and `LeastSpectrum.Sums.product_minimum`. The two interpreted-class lemmas
are `LeastSpectrum.Arrays.lemma2` and `LeastSpectrum.Arrays.lemma3`.
For the relational witness with quantifier elimination and amalgamation,
see `LeastSpectrum.ordinary_comparison`.

The graph is countable from the outset. A catalogue indexed by sentences
meets every finite request. Degree patterns and repeated subdivision
encode positive tests. Compactness then realizes the diagrams at all
relevant roots of each host in one target model.
-/

@[expose] public section

/-!
## Finite positive tests on graphs

A test uses only edges, inequalities, finite conjunctions and
existential witnesses. We give both its combinatorial semantics and its
translation into Mathlib first-order logic.
-/
noncomputable section
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace LeastSpectrum
universe u v
abbrev Rel (V : Type u) := V → V → Prop
def edge {V : Type u} [Language.graph.Structure V] (x y : V) : Prop :=
  RelMap adj ![x, y]

structure Weak {V : Type u} {W : Type v} (R : Rel V) (S : Rel W) (f : V → W) : Prop where
  inj : Function.Injective f
  map : ∀ ⦃x y⦄, R x y → S (f x) (f y)

inductive Test : Type → Type 1
  | arc {α} : α → α → Test α
  | diff {α} : α → α → Test α
  | both {α} : Test α → Test α → Test α
  | each {α ι} [Finite ι] : (ι → Test α) → Test α
  | someV {α} (ι : Type) [Finite ι] : Test (α ⊕ ι) → Test α
  | pull {α β} : (β → α) → Test β → Test α

namespace Test
variable {α β ι : Type} {V : Type u} {W : Type v}
def Holds (R : Rel V) : {α : Type} → Test α → (α → V) → Prop
  | _, .arc a b, x => R (x a) (x b)
  | _, .diff a b, x => x a ≠ x b
  | _, .both p q, x => p.Holds R x ∧ q.Holds R x
  | _, @Test.each _ _ _ ps, x => ∀ i, (ps i).Holds R x
  | _, @Test.someV _ _ _ p, x => ∃ y, p.Holds R (Sum.elim x y)
  | _, .pull f p, x => p.Holds R (x ∘ f)

theorem mono {R : Rel V} {S : Rel W} {f : V → W} (h : Weak R S f)
    (p : Test α) (x : α → V) (hp : p.Holds R x) : p.Holds S (f ∘ x) := by
  induction p with
  | arc => exact h.map hp
  | diff => exact h.inj.ne hp
  | both _ _ ip iq => exact ⟨ip x hp.1, iq x hp.2⟩
  | each _ ih => exact fun i => ih i x (hp i)
  | someV _ _ ih =>
    obtain ⟨y, hy⟩ := hp
    exact ⟨f ∘ y, by simpa only [Sum.comp_elim] using ih _ hy⟩
  | pull _ _ ih => exact ih _ hp

def formula : {α : Type} → Test α → Language.graph.Formula α
  | _, .arc a b => adj.formula₂ (var a) (var b)
  | _, .diff a b => ((var a).equal (var b)).not
  | _, .both p q => p.formula ⊓ q.formula
  | _, @Test.each _ _ _ ps => Formula.iInf (fun i => (ps i).formula)
  | _, @Test.someV _ ι _ p => Formula.iExs ι p.formula
  | _, .pull f p => p.formula.relabel f

theorem correct [Language.graph.Structure V] (p : Test α) (x : α → V) :
    p.formula.Realize x ↔ p.Holds edge x := by
  induction p with
  | arc a b =>
    simp only [formula, Holds, Formula.realize_rel₂, Term.realize_var, edge]
  | diff => simp [formula, Holds]
  | both _ _ ip iq => simp only [formula, Holds, Formula.realize_inf, ip, iq]
  | each _ ih => simp only [formula, Holds, Formula.realize_iInf, ih]
  | someV _ _ ih => simp only [formula, Holds, Formula.realize_iExs, ih]
  | pull _ _ ih => simp only [formula, Holds, Formula.realize_relabel, ih]

abbrev Bin := Test Bool
def interp (b : Bin) (R : Rel V) : Rel V := fun x y => b.Holds R (fun i => if i then y else x)
def useB (b : Bin) (a c : α) : Test α := b.pull fun i => if i then c else a
@[simp] theorem useB_spec {R : Rel V} (b : Bin) (a c : α) (x : α → V) :
    (useB b a c).Holds R x ↔ interp b R (x a) (x c) := by
  simp only [useB, Holds, interp, Function.comp_def, apply_ite x]

def star (b : Bin) (n : ℕ) (a : α) : Test α :=
  .someV (Fin n) (.both (.each fun i : Fin n => useB b (.inl a) (.inr i))
    (.each fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => .diff (.inr p.val.1) (.inr p.val.2)))

def High (R : Rel V) (n : ℕ) (a : V) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ ∀ i, R a (f i)

@[simp] theorem star_spec {R : Rel V} (b : Bin) (n : ℕ) (a : α) (x : α → V) :
    (star b n a).Holds R x ↔ High (interp b R) n (x a) := by
  simp only [star, Holds, useB_spec, Sum.elim_inl, Sum.elim_inr, High]
  apply exists_congr
  intro f
  constructor
  · rintro ⟨h, d⟩
    exact ⟨fun i j e => Classical.byContradiction fun hn => d ⟨(i,j),hn⟩ e, h⟩
  · rintro ⟨h, d⟩
    exact ⟨d, fun p => h.ne p.property⟩

def common (b : Bin) (a c : α) : Test α :=
  .someV Unit (.both (useB b (.inl a) (.inr ())) (useB b (.inl c) (.inr ())))

def Common (R : Rel V) (x y : V) := ∃ z, R x z ∧ R y z

@[simp] theorem common_spec {R : Rel V} (b : Bin) (a c : α) (x : α → V) :
    (common b a c).Holds R x ↔ Common (interp b R) (x a) (x c) := by
  simp only [common, Holds, useB_spec, Sum.elim_inl, Sum.elim_inr, Common]
  exact ⟨fun ⟨y,hy⟩ => ⟨y (),hy⟩, fun ⟨z,hz⟩ => ⟨fun _ => z,hz⟩⟩

def prior (b : Bin) : Bin :=
  .both (.diff false true) (.both (star b 3 false) (.both (star b 3 true) (common b false true)))

def Prior (R : Rel V) : Rel V := fun x y => x ≠ y ∧ High R 3 x ∧ High R 3 y ∧ Common R x y

theorem prior_spec (b : Bin) (R : Rel V) : interp (prior b) R = Prior (interp b R) := by
  funext x y
  apply propext
  simp [interp, prior, Holds, star_spec, common_spec, Prior]

def peel : ℕ → Bin
  | 0 => .arc false true
  | n+1 => prior (peel n)

theorem peel_interp (n : ℕ) (R : Rel V) : interp (peel n) R = Prior^[n] R := by
  induction n with
  | zero => rfl
  | succ n ih => rw [peel, prior_spec, ih, Function.iterate_succ_apply']

end Test
end LeastSpectrum

end

/-!
## Subdivision with recoverable vertices

Each original vertex receives its own leaves. A subdivision vertex is
indexed by its *unordered* pair of endpoints. The old graph is exactly
the common-neighbour relation on distinct vertices of degree at least
three. Iteration increases a lower bound for the size of every finite
subgraph of minimum degree two.
-/
noncomputable section
namespace LeastSpectrum
open Test
universe u v w
variable {V : Type u} {W : Type v} {Z : Type w}
variable {R : Rel V} {S : Rel W} {D : Rel Z}

theorem high_bound {n : ℕ} {a : V} (h : High R n a) (t : Finset V)
    (ht : ∀ y, R a y → y ∈ t) : n ≤ t.card := by
  obtain ⟨f, hf, he⟩ := h
  simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := t) f
    (fun i _ => ht _ (he i)) hf.injOn

theorem low_two {a b c : V} (h : ∀ y, R a y → y = b ∨ y = c) : ¬ High R 3 a := by
  classical
  intro hi
  have := high_bound hi {b, c} (by simpa using h)
  have := Finset.card_insert_le b ({c} : Finset V)
  simp only [Finset.card_singleton] at *
  omega

/-- An induced copy with at most isolated vertices outside its range. -/
structure Copy (R : Rel V) (S : Rel W) (f : V → W) : Prop where
  inj : Function.Injective f
  iff : ∀ x y, S (f x) (f y) ↔ R x y
  src : ∀ ⦃x y⦄, S x y → x ∈ Set.range f
  dst : ∀ ⦃x y⦄, S x y → y ∈ Set.range f

namespace Copy
variable {f : V → W} {g : W → Z}
theorem comp (h : Copy R S f) (k : Copy S D g) : Copy R D (g ∘ f) where
  inj := k.inj.comp h.inj
  iff x y := (k.iff _ _).trans (h.iff x y)
  src := by
    intro x y he
    obtain ⟨a,rfl⟩ := k.src he
    obtain ⟨b,rfl⟩ := k.dst he
    obtain ⟨c,rfl⟩ := h.src ((k.iff _ _).mp he)
    exact ⟨c,rfl⟩
  dst := by
    intro x y he
    obtain ⟨a,rfl⟩ := k.src he
    obtain ⟨b,rfl⟩ := k.dst he
    obtain ⟨c,rfl⟩ := h.dst ((k.iff _ _).mp he)
    exact ⟨c,rfl⟩

theorem high (h : Copy R S f) (n : ℕ) (x : V) : High S n (f x) ↔ High R n x := by
  constructor
  · rintro ⟨y,iy,hy⟩
    choose z hz using fun i => h.dst (hy i)
    refine ⟨z, fun i j e => iy (by rw [← hz i, ← hz j, e]), fun i => ?_⟩
    exact (h.iff _ _).mp (by rw [hz]; exact hy i)
  · rintro ⟨y,iy,hy⟩
    exact ⟨f ∘ y, h.inj.comp iy, fun i => (h.iff _ _).mpr (hy i)⟩

theorem common (h : Copy R S f) (x y : V) : Common S (f x) (f y) ↔ Common R x y := by
  constructor
  · rintro ⟨z,hx,hy⟩
    obtain ⟨a,rfl⟩ := h.dst hx
    exact ⟨a,(h.iff _ _).mp hx,(h.iff _ _).mp hy⟩
  · rintro ⟨z,hx,hy⟩
    exact ⟨f z,(h.iff _ _).mpr hx,(h.iff _ _).mpr hy⟩

theorem prior (h : Copy R S f) : Copy (Prior R) (Prior S) f where
  inj := h.inj
  iff x y := by simp only [Prior, ne_eq, h.inj.eq_iff, h.high, h.common]
  src := by rintro x y ⟨_,_,_,z,hx,_⟩; exact h.src hx
  dst := by rintro x y ⟨_,_,_,z,_,hy⟩; exact h.src hy

theorem iter (h : Copy R S f) (n : ℕ) : Copy (Prior^[n] R) (Prior^[n] S) f := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.prior
end Copy

def Thick (R : Rel V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, y ≠ z ∧ R x y ∧ R x z

def Large (R : Rel V) (n : ℕ) : Prop := ∀ s : Finset V, s.Nonempty → Thick R s → n ≤ s.card
def Sparse (R : Rel V) : Prop := ∀ ⦃x y⦄, R x y → High R 3 x → ¬High R 3 y

inductive Subd (V : Type u)
  | core (x : V)
  | mid (p : Finset V)
  | pad (x : V) (i : ℕ)

namespace Subd
open scoped Classical

def code : Subd V → V ⊕ Finset V ⊕ (V × ℕ)
  | core x => .inl x
  | mid p => .inr (.inl p)
  | pad x i => .inr (.inr (x,i))

instance [Countable V] : Countable (Subd V) :=
  Function.Injective.countable (f := code) (by intro a b; cases a <;> cases b <;> simp [code])

variable (G : SimpleGraph V)
def inc (x : V) (p : Finset V) := ∃ y, G.Adj x y ∧ p = {x,y}

def adj : Rel (Subd V)
  | core x, mid p | mid p, core x => inc G x p
  | core x, pad y _ | pad y _, core x => x = y
  | _, _ => False

def graph : SimpleGraph (Subd V) where
  Adj := adj G
  symm := ⟨by intros x y; cases x <;> cases y <;> simp [adj]⟩
  loopless := ⟨by intro x; cases x <;> simp [adj]⟩

theorem meet {x y : V} {z : Subd V} (e : x ≠ y)
    (hx : adj G (.core x) z) (hy : adj G (.core y) z) :
    G.Adj x y ∧ z = .mid {x,y} := by
  cases z with
  | core => contradiction
  | pad a i => exact False.elim (e (Eq.trans hx (Eq.symm hy)))
  | mid p =>
    obtain ⟨a,ha,pa⟩ := hx
    obtain ⟨b,_,pb⟩ := hy
    have hm : y ∈ ({x,a} : Finset V) := by rw [← pa,pb]; simp
    have : y = a := Finset.mem_singleton.mp ((Finset.mem_insert.mp hm).resolve_left (Ne.symm e))
    subst y
    exact ⟨ha,congrArg mid pa⟩

theorem core_iff {z : Subd V} : High (adj G) 3 z ↔ z ∈ Set.range core := by
  classical
  constructor
  · rintro h
    cases z with
    | core x => exact ⟨x,rfl⟩
    | pad x i =>
      exfalso
      exact low_two (b := core x) (c := core x) (by intro y; cases y <;> simp [adj]) h
    | mid p =>
      obtain ⟨f,fi,fe⟩ := h
      have h0 := fe 0
      cases eq : f 0 with
      | core x =>
        rw [eq] at h0
        obtain ⟨y,_,rfl⟩ := h0
        exfalso
        refine low_two (R := adj G) (a := mid {x,y}) (b := core x) (c := core y) ?_ ⟨f,fi,fe⟩
        intro z hz
        cases z with
        | core a =>
          obtain ⟨b,_,e⟩ := hz
          have : a ∈ ({x,y} : Finset V) := by rw [e]; simp
          simpa using this
        | _ => contradiction
      | _ => rw [eq] at h0; contradiction
  · rintro ⟨x,rfl⟩
    exact ⟨fun i => pad x i.val, fun _ _ e => Fin.ext (pad.inj e).2, fun _ => rfl⟩

theorem sparse : Sparse (adj G) := by
  intro x y e hx hy
  obtain ⟨a,rfl⟩ := (core_iff G).mp hx
  obtain ⟨b,rfl⟩ := (core_iff G).mp hy
  contradiction

theorem recovers : Copy G.Adj (Prior (adj G)) core where
  inj := fun _ _ => core.inj
  iff x y := by
    constructor
    · rintro ⟨hne,_,_,z,hx,hy⟩
      exact (meet G (fun h => hne (congrArg core h)) hx hy).1
    · intro h
      exact ⟨fun e => h.ne (core.inj e), (core_iff G).mpr ⟨_,rfl⟩, (core_iff G).mpr ⟨_,rfl⟩,
        mid {x,y}, ⟨y,h,rfl⟩, ⟨x,h.symm,Finset.pair_comm x y⟩⟩
  src := fun _ _ h => (core_iff G).mp h.2.1
  dst := fun _ _ h => (core_iff G).mp h.2.2.1

theorem other {s : Finset (Subd V)} (h : Thick (adj G) s)
    {x : V} {p : Subd V} (hp : p ∈ s) (e : adj G (.core x) p) :
    ∃ y, core y ∈ s ∧ G.Adj x y ∧ p = mid {x,y} := by
  obtain ⟨a,ha,b,hb,d,ea,eb⟩ := h _ hp
  have ex : ∃ q ∈ s, core x ≠ q ∧ adj G q p := by
    by_cases hxa : core x = a
    · exact ⟨b,hb,hxa.symm ▸ d,(graph G).symm.symm _ _ eb⟩
    · exact ⟨a,ha,hxa,(graph G).symm.symm _ _ ea⟩
  obtain ⟨q,hq,dq,eq⟩ := ex
  cases q with
  | core y => exact ⟨y,hq,meet G (fun he => dq (congrArg _ he)) e eq⟩
  | _ => cases p <;> contradiction

theorem large {n : ℕ} (hG : Large G.Adj n) : Large (adj G) (n+1) := by
  classical
  intro s hs ht
  let t := s.preimage core (show Function.Injective (@core V) from fun _ _ => core.inj).injOn
  have mem (x : V) : x ∈ t ↔ core x ∈ s := Finset.mem_preimage
  have hn : t.Nonempty := by
    obtain ⟨p,hp⟩ := hs
    obtain ⟨q,hq,_,_,_,e,_⟩ := ht _ hp
    cases p with
    | core x => exact ⟨x,(mem _).mpr hp⟩
    | _ =>
      cases q with
      | core y => exact ⟨y,(mem _).mpr hq⟩
      | _ => contradiction
  have htt : Thick G.Adj t := by
    intro x hx
    obtain ⟨p,hp,q,hq,d,ep,eq⟩ := ht _ ((mem _).mp hx)
    obtain ⟨y,hy,ey,rfl⟩ := other G ht hp ep
    obtain ⟨z,hz,ez,rfl⟩ := other G ht hq eq
    exact ⟨y,(mem _).mpr hy,z,(mem _).mpr hz,by rintro rfl; contradiction,ey,ez⟩
  have hlt : t.image core ⊂ s := by
    refine ⟨Finset.image_subset_iff.mpr (fun x hx => (mem _).mp hx), ?_⟩
    obtain ⟨x,hx⟩ := hn
    obtain ⟨p,hp,_,_,_,ep,_⟩ := ht _ ((mem _).mp hx)
    obtain ⟨y,_,_,rfl⟩ := other G ht hp ep
    intro hsub
    have := hsub hp
    simp at this
  have hh := Finset.card_lt_card hlt
  rw [Finset.card_image_of_injective _ (fun _ _ => core.inj)] at hh
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (hG _ hn htt) hh)
end Subd

/-- A graph with the original relation recovered after `n + 1` decoding steps. -/
theorem stretch [Countable V] (G : SimpleGraph V) (n : ℕ) :
    ∃ (W : Type u) (H : SimpleGraph W) (f : V → W),
      Copy G.Adj (Prior^[n+1] H.Adj) f ∧ Large H.Adj (n+1) ∧ Sparse H.Adj ∧ Countable W := by
  induction n with
  | zero =>
    exact ⟨_,Subd.graph G,Subd.core,Subd.recovers G,Subd.large G (fun _ _ _ => Nat.zero_le _),
      Subd.sparse G,inferInstance⟩
  | succ n ih =>
    obtain ⟨W,H,f,c,l,_,hw⟩ := ih
    refine ⟨_,Subd.graph H,Subd.core ∘ f,?_,Subd.large H l,Subd.sparse H,inferInstance⟩
    rw [Function.iterate_succ_apply]
    exact c.comp ((Subd.recovers H).iter (n+1))
end LeastSpectrum

end

/-!
## Countably many positive vertex labels

A hub has at least five neighbours. It carries a ray of degree-three
vertices, except for one degree-four vertex at distance label + 1.
The only other connections between hubs go through degree-two vertices.
Thus a non-backtracking walk through vertices of degree at least three reads the label exactly.
-/

noncomputable section
namespace LeastSpectrum
open Test
universe u v
variable {V : Type u} {W : Type v} {α : Type}

def Trail (R : Rel V) : ℕ → V → V → Prop
  | 0, _, x => High R 4 x
  | n+1, p, x => High R 3 x ∧ ∃ y, R x y ∧ p ≠ y ∧ Trail R n x y

def Mark (R : Rel V) (n : ℕ) (x : V) :=
  High R 5 x ∧ ∃ y, R x y ∧ Trail R n x y

def trail (b : Bin) : ℕ → {α : Type} → α → α → Test α
  | 0, _, _, x => star b 4 x
  | n+1, _, p, x => .both (star b 3 x) (.someV Unit
      (.both (useB b (.inl x) (.inr ())) (.both (.diff (.inl p) (.inr ()))
        (trail b n (.inl x) (.inr ())))))

def mark (b : Bin) (n : ℕ) (x : α) : Test α :=
  .both (star b 5 x) (.someV Unit
    (.both (useB b (.inl x) (.inr ())) (trail b n (.inl x) (.inr ()))))

theorem exists_unit {P : V → Prop} : (∃ f : Unit → V, P (f ())) ↔ ∃ x, P x :=
  ⟨fun ⟨f,h⟩ => ⟨f (),h⟩, fun ⟨x,h⟩ => ⟨fun _ => x,h⟩⟩

@[simp] theorem trail_spec (b : Bin) (R : Rel V) (n : ℕ) (p x : α) (a : α → V) :
    (trail b n p x).Holds R a ↔ Trail (interp b R) n (a p) (a x) := by
  induction n generalizing α with
  | zero => simp [trail, Trail]
  | succ n ih =>
    simp only [trail, Holds, useB_spec, star_spec, Sum.elim_inl, Sum.elim_inr, ih, Trail]
    exact and_congr Iff.rfl (exists_unit (P := fun y => interp b R (a x) y ∧ a p ≠ y ∧ Trail (interp b R) n (a x) y))

@[simp] theorem mark_spec (b : Bin) (R : Rel V) (n : ℕ) (x : α) (a : α → V) :
    (mark b n x).Holds R a ↔ Mark (interp b R) n (a x) := by
  simp only [mark, Holds, useB_spec, star_spec, Sum.elim_inl, Sum.elim_inr, trail_spec, Mark]
  exact and_congr Iff.rfl (exists_unit (P := fun y => interp b R (a x) y ∧
    Trail (interp b R) n (a x) y))

theorem Copy.trail {R : Rel V} {S : Rel W} {f : V → W} (c : Copy R S f)
    (n : ℕ) (p x : V) : Trail S n (f p) (f x) ↔ Trail R n p x := by
  induction n generalizing p x with
  | zero => exact c.high 4 x
  | succ n ih =>
    rw [Trail, Trail, c.high]
    refine and_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨y,e,d,h⟩
      obtain ⟨a,rfl⟩ := c.dst e
      exact ⟨a,(c.iff _ _).mp e, fun ee => d (congrArg f ee),(ih _ _).mp h⟩
    · rintro ⟨y,e,d,h⟩
      exact ⟨f y,(c.iff _ _).mpr e,c.inj.ne d,(ih _ _).mpr h⟩

theorem Copy.mark {R : Rel V} {S : Rel W} {f : V → W} (c : Copy R S f)
    (n : ℕ) (x : V) : Mark S n (f x) ↔ Mark R n x := by
  rw [Mark, Mark, c.high]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨y,e,h⟩
    obtain ⟨a,rfl⟩ := c.dst e
    exact ⟨a,(c.iff _ _).mp e,(c.trail _ _ _).mp h⟩
  · rintro ⟨y,e,h⟩
    exact ⟨f y,(c.iff _ _).mpr e,(c.trail _ _ _).mpr h⟩

inductive Pin (V : Type u)
  | stem (x : V) (i : ℕ)
  | leaf (x : V) (i j : ℕ)
  | bridge (x y : V)

namespace Pin
def code : Pin V → (V × ℕ) ⊕ (V × ℕ × ℕ) ⊕ (V × V)
  | stem x i => .inl (x,i)
  | leaf x i j => .inr (.inl (x,i,j))
  | bridge x y => .inr (.inr (x,y))

instance [Countable V] : Countable (Pin V) :=
  Function.Injective.countable (f := code) (by intro a b; cases a <;> cases b <;> simp [code])

variable (lab : V → ℕ) (B : Rel V)
def adj : Rel (Pin V)
  | stem x i, stem y j => x = y ∧ (i+1 = j ∨ j+1 = i)
  | stem x i, leaf y j k | leaf y j k, stem x i =>
    x = y ∧ i = j ∧ (i = 0 ∨ k = 0 ∨ (i = lab x + 1 ∧ k = 1))
  | stem x i, bridge y z | bridge y z, stem x i => i = 0 ∧ B y z ∧ (x = y ∨ x = z)
  | _, _ => False

def graph : SimpleGraph (Pin V) where
  Adj := adj lab B
  symm := ⟨by
    intro x y
    cases x <;> cases y <;> simp [adj]; grind⟩
  loopless := ⟨by intro x; cases x <;> simp [adj]⟩

abbrev hub (x : V) := stem x 0

theorem is_stem {z : Pin V} (h : High (adj lab B) 3 z) : ∃ x i, z = stem x i := by
  cases z with
  | stem x i => exact ⟨x,i,rfl⟩
  | leaf x i k =>
    exfalso
    refine low_two (b := stem x i) (c := stem x i) ?_ h
    intro y
    cases y <;> simp [adj]; grind
  | bridge x y =>
    exfalso
    refine low_two (b := hub x) (c := hub y) ?_ h
    intro z
    cases z <;> simp [adj, hub]; grind

theorem to_three {n : ℕ} (hn : 3 ≤ n) {x : V} {R : Rel V} (h : High R n x) : High R 3 x := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f ∘ Fin.castLE hn,hf.comp (Fin.castLE_injective hn),fun _ => he _⟩

theorem arm_three (x : V) (i : ℕ) : High (adj lab B) 3 (stem x (i+1)) := by
  refine ⟨![stem x i, stem x (i+2), leaf x (i+1) 0],?_,?_⟩
  · intro j k
    fin_cases j <;> fin_cases k <;> simp
  · intro j
    fin_cases j <;> simp [adj]

theorem arm_bound (x : V) (i : ℕ) {n : ℕ} (h : High (adj lab B) n (stem x (i+1))) :
    n ≤ 4 ∧ (i ≠ lab x → n ≤ 3) := by
  classical
  let t : Finset (Pin V) := {stem x i, stem x (i+2), leaf x (i+1) 0}
  have ht : t.card ≤ 3 := by
    have := Finset.card_insert_le (stem x i) ({stem x (i+2), leaf x (i+1) 0} : Finset _)
    have h' := Finset.card_insert_le (stem x (i+2)) ({leaf x (i+1) 0} : Finset _)
    rw [Finset.card_singleton] at h'
    exact this.trans (Nat.succ_le_succ h')
  have mem : ∀ y, adj lab B (stem x (i+1)) y →
      y ∈ t ∨ (i = lab x ∧ y = leaf x (i+1) 1) := by
    intro y
    cases y <;> simp [adj,t] <;> grind
  constructor
  · have h' := high_bound h (insert (leaf x (i+1) 1) t)
      (by intro y hy; rw [Finset.mem_insert]; specialize mem y hy; tauto)
    exact h'.trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ht))
  · intro e
    exact (high_bound h t (fun y hy => (mem y hy).resolve_right (fun hc => e hc.1))).trans ht

theorem arm_four (x : V) (i : ℕ) : High (adj lab B) 4 (stem x (i+1)) ↔ i = lab x := by
  refine ⟨fun h => Classical.byContradiction fun e => absurd ((arm_bound lab B x i h).2 e)
    (by decide), ?_⟩
  intro hi
  refine ⟨![stem x i, stem x (i+2), leaf x (i+1) 0, leaf x (i+1) 1],?_,?_⟩
  · intro j k
    fin_cases j <;> fin_cases k <;> simp
  · intro j
    fin_cases j <;> simp [adj, hi]

theorem five_iff (z : Pin V) : High (adj lab B) 5 z ↔ ∃ x, z = hub x := by
  constructor
  · intro h
    obtain ⟨x,i,rfl⟩ := is_stem lab B (to_three (by decide : 3 ≤ 5) h)
    cases i with
    | zero => exact ⟨x,rfl⟩
    | succ i => exact False.elim (by have := (arm_bound lab B x i h).1; omega)
  · rintro ⟨x,rfl⟩
    exact ⟨fun i => leaf x 0 i.val, fun _ _ e => Fin.ext (leaf.inj e).2.2,
      fun i => ⟨rfl,rfl,Or.inl rfl⟩⟩

theorem trail_stem {n : ℕ} {p z : Pin V} (h : Trail (adj lab B) n p z) :
    ∃ x i, z = stem x i := by
  apply is_stem lab B
  cases n with
  | zero => exact to_three (by decide : 3 ≤ 4) h
  | succ => exact h.1

theorem along (x : V) (i n : ℕ) :
    Trail (adj lab B) n (stem x i) (stem x (i+1)) ↔ i + n = lab x := by
  induction n generalizing i with
  | zero => exact arm_four lab B x i
  | succ n ih =>
    rw [Trail]
    constructor
    · rintro ⟨_,y,e,d,h⟩
      obtain ⟨z,j,rfl⟩ := trail_stem lab B h
      simp only [adj] at e
      obtain ⟨rfl,hj⟩ := e
      have : j = i+2 := by simp at d; omega
      subst j
      have := (ih (i+1)).mp h
      omega
    · intro he
      exact ⟨arm_three lab B _ _,stem x (i+2),⟨rfl,Or.inl rfl⟩,by simp,
        (ih (i+1)).mpr (by omega)⟩

theorem reads (n : ℕ) (z : Pin V) :
    Mark (adj lab B) n z ↔ ∃ x, z = hub x ∧ lab x = n := by
  rw [Mark, five_iff]
  constructor
  · rintro ⟨⟨x,rfl⟩,y,e,h⟩
    obtain ⟨a,j,rfl⟩ := trail_stem lab B h
    simp [adj] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨x,rfl,by simpa using ((along lab B x 0 n).mp h).symm⟩
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨⟨x,rfl⟩,stem x 1,⟨rfl,Or.inl rfl⟩,(along lab B x 0 _).mpr (by simp)⟩

theorem linked {x y : V} (d : x ≠ y) :
    Common (adj lab B) (hub x) (hub y) ↔ B x y ∨ B y x := by
  constructor
  · rintro ⟨z,hx,hy⟩
    cases z <;> simp [adj] at hx hy <;> grind
  · rintro (h|h)
    · exact ⟨bridge x y,⟨rfl,h,Or.inl rfl⟩,⟨rfl,h,Or.inr rfl⟩⟩
    · exact ⟨bridge y x,⟨rfl,h,Or.inr rfl⟩,⟨rfl,h,Or.inl rfl⟩⟩
end Pin

theorem Copy.reads {lab : V → ℕ} {B : Rel V} {S : Rel W} {f : Pin V → W}
    (c : Copy (Pin.adj lab B) S f) (n : ℕ) (z : W) :
    Mark S n z ↔ ∃ x, z = f (Pin.hub x) ∧ lab x = n := by
  constructor
  · intro h
    obtain ⟨y,hy,_⟩ := h.2
    obtain ⟨w,rfl⟩ := c.src hy
    obtain ⟨x,rfl,hx⟩ := (Pin.reads _ _ _ _).mp ((c.mark _ _).mp h)
    exact ⟨x,rfl,hx⟩
  · rintro ⟨x,rfl,rfl⟩
    exact (c.mark _ _).mpr ((Pin.reads _ _ _ _).mpr ⟨x,rfl,rfl⟩)
end LeastSpectrum

end

/-!
## Graph records for a countable language

We use a single language with countably many function and relation symbols
of every arity. A key is a formula with an ordered list of free variables.
The extra argument `none` selects a structure. Position vertices make
the order of arguments visible even when the tuple has repetitions.
-/
noncomputable section
namespace LeastSpectrum
open Test FirstOrder FirstOrder.Language

def U : Language.{0,0} := ⟨fun _ => ℕ, fun _ => ℕ⟩
instance : Countable U.Symbols := by unfold Language.Symbols U; infer_instance

abbrev Key := Σ n : ℕ, U.Formula (Fin n)
abbrev Args (k : Key) := Option (Fin k.1)
abbrev Table (A : Type) := ∀ k : Key, (Args k → A) → Prop

inductive Role
  | datum
  | record (k : Key)
  | port (i : ℕ)

namespace Role
def code : Role → Unit ⊕ Key ⊕ ℕ
  | datum => .inl ()
  | record k => .inr (.inl k)
  | port i => .inr (.inr i)

instance : Countable Role :=
  Function.Injective.countable (f := code) (by intro a b; cases a <;> cases b <;> simp [code])
def num := (Countable.exists_injective_nat Role).choose
theorem inj : Function.Injective num := (Countable.exists_injective_nat Role).choose_spec
end Role

def pos {k : Key} : Args k → ℕ
  | none => 0
  | some i => i.val+1
theorem pos_inj (k : Key) : Function.Injective (pos (k := k)) := by
  intro i j
  cases i <;> cases j <;> simp [pos, Fin.ext_iff]

structure Row (A : Type) where
  key : Key
  arg : Args key → A

instance {A : Type} [Countable A] : Countable (Row A) :=
  Function.Injective.countable (f := fun r : Row A =>
    (⟨r.key,r.arg⟩ : Σ k : Key, Args k → A)) (by
      rintro ⟨k,x⟩ ⟨l,y⟩ h
      cases h
      rfl)

inductive Item (A : Type)
  | data (x : A)
  | recd (r : Row A)
  | slot (r : Row A) (i : Args r.key)

namespace Item
variable {A : Type}
def code : Item A → A ⊕ Row A ⊕ (Σ r : Row A, Args r.key)
  | data x => .inl x
  | recd r => .inr (.inl r)
  | slot r i => .inr (.inr ⟨r,i⟩)

instance [Countable A] : Countable (Item A) :=
  Function.Injective.countable (f := code) (by
    intro a b
    cases a <;> cases b <;> simp [code])

def role : Item A → Role
  | data _ => .datum
  | recd r => .record r.key
  | slot r i => .port (pos (k := r.key) i)

def link (P : Table A) : Rel (Item A)
  | recd r, slot s _ => r = s ∧ P r.key r.arg
  | slot r i, data x => r.arg i = x
  | _, _ => False

def node (x : Item A) := Pin.hub x
def lab (x : Item A) := Role.num x.role

variable {W : Type} {S : Rel W} {P : Table A} {f : Pin (Item A) → W}
theorem detects (c : Copy (Pin.adj lab (link P)) S f) (r : Role) (z : W) :
    Mark S (Role.num r) z ↔ ∃ x, z = f (node x) ∧ x.role = r := by
  rw [c.reads]
  simp only [lab, Role.inj.eq_iff, node]

theorem near (c : Copy (Pin.adj lab (link P)) S f) {x y : Item A} (d : x ≠ y) :
    Common S (f (node x)) (f (node y)) ↔ link P x y ∨ link P y x :=
  (c.common _ _).trans (Pin.linked _ _ d)

theorem read_row (c : Copy (Pin.adj lab (link P)) S f) {k : Key} {z : W}
    (h : Mark S (Role.num (.record k)) z) :
    ∃ a : Args k → A, z = f (node (recd ⟨k,a⟩)) := by
  obtain ⟨x,rfl,hx⟩ := (detects c _ _).mp h
  cases x with
  | recd r =>
    obtain ⟨l,a⟩ := r
    simp [role] at hx
    subst l
    exact ⟨a,rfl⟩
  | _ => contradiction

theorem read_arg (c : Copy (Pin.adj lab (link P)) S f) (r : Row A) (i : Args r.key)
    (x : W) (hd : Mark S (Role.num .datum) x)
    (hp : ∃ z, Mark S (Role.num (.port (pos (k := r.key) i))) z ∧
      Common S (f (node (recd r))) z ∧ Common S z x) :
    P r.key r.arg ∧ x = f (node (data (r.arg i))) := by
  obtain ⟨d,rfl,hd⟩ := (detects c _ _).mp hd
  obtain ⟨z,hz,h1,h2⟩ := hp
  obtain ⟨p,rfl,he⟩ := (detects c _ _).mp hz
  cases d with
  | data a =>
    cases p with
    | slot t j =>
      have h := (near c (by simp : recd r ≠ slot t j)).mp h1
      simp only [link,or_false] at h
      obtain ⟨rfl,ht⟩ := h
      have ej := pos_inj r.key (Role.port.inj he)
      subst j
      have ha := (near c (by simp : slot r i ≠ data a)).mp h2
      simp only [link,or_false] at ha
      exact ⟨ht,by rw [ha]⟩
    | _ => contradiction
  | _ => contradiction

end Item

def slotTest {α : Type} (b : Bin) (r a : α) (j : ℕ) : Test α :=
  .both (mark b (Role.num .datum) a)
    (.someV Unit (.both (mark b (Role.num (.port j)) (.inr ()))
      (.both (common b (.inl r) (.inr ())) (common b (.inr ()) (.inl a)))))

def lookup (b : Bin) (k : Key) : Test (Args k) :=
  .someV Unit (.both (mark b (Role.num (.record k)) (.inr ()))
    (.each fun i : Args k => slotTest b (.inr ()) (.inl i) (pos (k := k) i)))

def Recorded {W : Type} (S : Rel W) (k : Key) (x : Args k → W) : Prop :=
  ∃ r, Mark S (Role.num (.record k)) r ∧ ∀ i, Mark S (Role.num .datum) (x i) ∧
    ∃ z, Mark S (Role.num (.port (pos (k := k) i))) z ∧ Common S r z ∧ Common S z (x i)

theorem lookup_spec {W : Type} (R : Rel W) (b : Bin) (k : Key) (x : Args k → W) :
    (lookup b k).Holds R x ↔ Recorded (interp b R) k x := by
  simp only [lookup, slotTest, Holds, mark_spec, common_spec, Sum.elim_inr, Sum.elim_inl, Recorded]
  constructor
  · rintro ⟨r,hr,h⟩
    refine ⟨r (),hr,fun i => ?_⟩
    obtain ⟨d,z,hz⟩ := h i
    exact ⟨d,z (),hz⟩
  · rintro ⟨r,hr,h⟩
    refine ⟨fun _ => r,hr,fun i => ?_⟩
    obtain ⟨d,z,hz⟩ := h i
    exact ⟨d,fun _ => z,hz⟩

namespace Item
variable {A W : Type} {S : Rel W} {P : Table A} {f : Pin (Item A) → W}
def put (f : Pin (Item A) → W) (a : A) := f (node (data a))

theorem put_inj (c : Copy (Pin.adj lab (link P)) S f) : Function.Injective (put f) :=
  fun _ _ e => data.inj (Pin.stem.inj (c.inj e)).1

theorem records (c : Copy (Pin.adj lab (link P)) S f) (k : Key) (a : Args k → A) (h : P k a) :
    Recorded S k (put f ∘ a) := by
  let r : Row A := ⟨k,a⟩
  refine ⟨f (node (recd r)),(detects c _ _).mpr ⟨_,rfl,rfl⟩,fun i => ?_⟩
  refine ⟨(detects c _ _).mpr ⟨data (a i),rfl,rfl⟩,f (node (slot r i)),
    (detects c _ _).mpr ⟨_,rfl,rfl⟩,?_,?_⟩
  · exact (near c (by simp : recd r ≠ slot r i)).mpr (.inl ⟨rfl,h⟩)
  · exact (near c (by simp : slot r i ≠ data (a i))).mpr (.inl rfl)

theorem reads [Nonempty A] (c : Copy (Pin.adj lab (link P)) S f) (k : Key) (x : Args k → W)
    (h : Recorded S k x) : P k (Function.invFun (put f) ∘ x) := by
  obtain ⟨z,hz,h⟩ := h
  obtain ⟨a,rfl⟩ := read_row c hz
  have ha (i : Args k) := read_arg c ⟨k,a⟩ i (x i) (h i).1 (h i).2
  have e : Function.invFun (put f) ∘ x = a := by
    funext i
    rw [Function.comp_apply, (ha i).2]
    exact Function.leftInverse_invFun (put_inj c) _
  rw [e]
  exact (ha none).1
end Item

/-- A graph carrying a table, together with the verified encoder and decoder. -/
structure Codec {A : Type} (P : Table A) (g : ℕ) where
  V : Type
  G : SimpleGraph V
  en : A → V
  de : V → A
  test : (k : Key) → Test (Args k)
  inj : Function.Injective en
  write : ∀ k a, P k a → (test k).Holds G.Adj (en ∘ a)
  read : ∀ k x, (test k).Holds G.Adj x → P k (de ∘ x)
  large : Large G.Adj g
  sparse : Sparse G.Adj
  countable : Countable V

theorem codec_exists {A : Type} [Nonempty A] [Countable A] (P : Table A) (g : ℕ) : Nonempty (Codec P g) := by
  obtain ⟨W,H,f,c,l,s,hw⟩ := stretch (Pin.graph Item.lab (Item.link P)) g
  have cp : Copy (Pin.adj Item.lab (Item.link P)) (interp (peel (g+1)) H.Adj) f := by
    rw [peel_interp]
    exact c
  refine ⟨⟨W,H,Item.put f,Function.invFun (Item.put f),lookup (peel (g+1)),
    Item.put_inj cp,?_,?_,fun t hn ht => (Nat.le_succ g).trans (l t hn ht),s,hw⟩⟩
  · intro k a h
    exact (lookup_spec _ _ _ _).mpr (Item.records cp k a h)
  · intro k x h
    exact Item.reads cp k x ((lookup_spec _ _ _ _).mp h)
end LeastSpectrum

end

/-!
## Realizing diagrams at a prescribed cardinal

The index type of a family of requirements is unrestricted. Only the
language and the set of names have to fit in the requested cardinal.
The proof uses compactness for a directed union followed by
Löwenheim–Skolem in the language with those names.
-/
noncomputable section
namespace LeastSpectrum
open FirstOrder FirstOrder.Language Cardinal
universe u v w z t
variable {L : Language.{v,w}} {X : Type u} {M : Type z} {N : Type t}
  [L.Structure M] [L.Structure N]

theorem close_iff [Nonempty M] [DecidableEq X] (p : L.Formula X) :
    M ⊨ p.exClosure ↔ ∃ x : X → M, p.Realize x := by
  rw [← Formula.exists_realize_equivSentence_iff_realize_exClosure]
  exact exists_congr fun x => by
    simpa only [_root_.Equiv.symm_apply_apply] using
      (Formula.realize_equivSentence_symm M (Formula.equivSentence p) x).symm

theorem transfer [Nonempty M] [Nonempty N] (h : M ≅[L] N) (p : L.Formula X)
    (hp : ∃ x : X → M, p.Realize x) : ∃ x : X → N, p.Realize x := by
  classical
  exact (close_iff p).mp ((h.realize_sentence _).mp ((close_iff p).mpr hp))

theorem equiv_of_complete {T : L.Theory} (h : T.IsComplete)
    (M : Type z) (N : Type t) [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] : M ≅[L] N :=
  (h.eq_complete_theory M).symm.trans (h.eq_complete_theory N)

theorem realize_varying {ι : Type*} {T : L.Theory}
    (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ)
    (hl : lift.{u} L.card ≤ lift.{max v w} κ) (hx : #X ≤ κ)
    (p : ι → L.Formula X)
    (h : ∀ s : Finset ι, ∃ M : Theory.ModelType.{v,w,z} T, Infinite M ∧
      ∃ x : X → M, ∀ i ∈ s, (p i).Realize x) :
    ∃ B : Theory.ModelType.{v,w,u} T, #B = κ ∧ ∃ x : X → B, ∀ i, (p i).Realize x := by
  classical
  let j := L.lhomWithConstants X
  let b := j.onTheory (T ∪ L.infiniteTheory)
  let d : ι → L[[X]].Sentence := fun i => Formula.equivSentence (p i)
  let F : Finset ι → L[[X]].Theory := fun s => b ∪ d '' (s : Set ι)
  let D : L[[X]].Theory := ⋃ s, F s
  have hb : b ⊆ D := Set.Subset.trans (show b ⊆ F ∅ from Set.subset_union_left)
    (Set.subset_iUnion F ∅)
  have hd (i : ι) : d i ∈ D := Set.mem_iUnion.mpr
    ⟨{i}, Or.inr ⟨i,Finset.mem_singleton_self _,rfl⟩⟩
  have sat : D.IsSatisfiable := by
    have mono : Monotone F := fun _ _ he => Set.union_subset_union_right _ (Set.image_mono he)
    apply (Theory.isSatisfiable_directed_union_iff mono.directed_le).mpr
    intro s
    obtain ⟨M,hM,x,hx'⟩ := h s
    let := constantsOn.structure x
    have mb : M ⊨ b := (j.onTheory_model _).mpr
      (Theory.Model.union (inferInstance : M ⊨ T) (inferInstance : M ⊨ L.infiniteTheory))
    have mf : M ⊨ F s := by
      apply mb.union
      refine ⟨?_⟩
      rintro _ ⟨i,hi,rfl⟩
      exact (Formula.realize_equivSentence M (p i)).mpr (hx' i hi)
    exact Theory.Model.isSatisfiable M
  have im (B : D.ModelType) : Infinite B := by
    let := j.reduct B
    have hm : B ⊨ T ∪ L.infiniteTheory := (j.onTheory_model _).mp (B.is_model.mono hb)
    exact (L.model_infiniteTheory_iff).mp (hm.mono Set.subset_union_right)
  have bound : lift.{u} L[[X]].card ≤ lift.{max v w u} κ := by
    rw [card_withConstants, lift_add, lift_lift, lift_lift]
    rw [lift_umax.{u, max v w}]
    exact add_le_of_le (aleph0_le_lift.mpr hk) hl (lift_le.mpr hx)
  obtain ⟨B,hB⟩ := Theory.exists_model_card_eq ⟨sat.some,im sat.some⟩ κ hk bound
  let := j.reduct B
  have hm : B ⊨ T ∪ L.infiniteTheory := (j.onTheory_model _).mp (B.is_model.mono hb)
  have mt : B ⊨ T := hm.mono Set.subset_union_left
  refine ⟨mt.bundled,hB,fun x => (L.con x : B),fun i => ?_⟩
  exact (Formula.realize_equivSentence B (p i)).mp (D.realize_sentence_of_mem (hd i))

theorem realize_family {ι : Type*} {T : L.Theory} (M : Type z) [L.Structure M] [Infinite M]
    [M ⊨ T] (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ)
    (hl : lift.{u} L.card ≤ lift.{max v w} κ) (hx : #X ≤ κ)
    (p : ι → L.Formula X)
    (h : ∀ s : Finset ι, ∃ x : X → M, ∀ i ∈ s, (p i).Realize x) :
    ∃ B : Theory.ModelType.{v,w,u} T, #B = κ ∧ ∃ x : X → B, ∀ i, (p i).Realize x := by
  apply realize_varying κ hk hl hx p
  intro s
  exact ⟨Theory.ModelType.of T M,(inferInstance : Infinite M),h s⟩

/-- The finite tuple definition of an elementary embedding follows from
preservation of the positive diagram including the negated formulas. -/
theorem elementary_of_truth (f : M → N)
    (h : ∀ {n} (p : L.Formula (Fin n)) (x : Fin n → M),
      p.Realize x → p.Realize (f ∘ x)) : Nonempty (M ↪ₑ[L] N) := by
  refine ⟨⟨f,fun {n} p x => ⟨?_,h p x⟩⟩⟩
  intro hp
  by_contra hn
  exact Formula.realize_not.mp (h p.not x (Formula.realize_not.mpr hn)) hp

theorem count_bound (L : Language.{v,w}) [Countable L.Symbols] {κ : Cardinal.{u}}
    (h : ℵ₀ ≤ κ) : lift.{u} L.card ≤ lift.{max v w} κ :=
  (lift_le_aleph0.mpr mk_le_aleph0).trans (aleph0_le_lift.mpr h)

instance : Countable Language.graph.Symbols := by
  have : Countable (Σ n, Language.graph.Relations n) :=
    inferInstanceAs (Countable (Σ n, Language.graph.Relations n))
  exact inferInstanceAs (Countable ((Σ _ : ℕ, Empty) ⊕ (Σ n, Language.graph.Relations n)))

end LeastSpectrum

end

/-!
## The input side of the reduction

A datum is a pair consisting of a sentence and a natural number. The
first position of a record selects the catalogue entry for that sentence.
All other positions supply natural numbers. This makes it
possible to share the data between records. No class equivalence relation
or internal satisfaction predicate is required in nonstandard models.
-/

noncomputable section
namespace LeastSpectrum
open FirstOrder FirstOrder.Language Cardinal
universe u v w z t

/-- All countable languages, including their functions and constants, fit in U. -/
theorem rename (L : Language.{v,w}) [Countable L.Symbols] : ∃ j : L →ᴸ U, j.Injective := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat L.Symbols
  refine ⟨⟨fun {n} a => e (.inl ⟨n,a⟩), fun {n} a => e (.inr ⟨n,a⟩)⟩, ?_, ?_⟩
  · intro n x y h
    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (he h))).2
  · intro n x y h
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (he h))).2

/-- A countable list of structures meeting every sentence realizable
on the natural numbers. Multiple sentences can select the same structure. -/
structure Catalogue where
  entry : U.Sentence → U.Structure ℕ
  hit : ∀ (p : U.Sentence) (A : U.Structure ℕ),
    @Sentence.Realize U ℕ A p → @Sentence.Realize U ℕ (entry p) p

def catalogue : Catalogue := by
  classical
  have one (p : U.Sentence) : ∃ B : U.Structure ℕ, ∀ A : U.Structure ℕ,
      @Sentence.Realize U ℕ A p → @Sentence.Realize U ℕ B p := by
    by_cases h : ∃ A : U.Structure ℕ, @Sentence.Realize U ℕ A p
    · obtain ⟨B,hB⟩ := h
      exact ⟨B,fun _ _ => hB⟩
    · exact ⟨Language.Inhabited.trivialStructure U,fun A hp => (h ⟨A,hp⟩).elim⟩
  choose D hD using one
  exact ⟨D,hD⟩

abbrev Atom := U.Sentence × ℕ

def database (D : Catalogue) : Table Atom := fun k a =>
  let _ := D.entry (a none).1
  k.2.Realize (fun i => (a (some i)).2)

structure Machine (g : ℕ) where
  book : Catalogue
  code : Codec (database book) g

def from_catalogue (D : Catalogue) (g : ℕ) : Machine g :=
  ⟨D,Classical.choice (codec_exists (database D) g)⟩

variable {g : ℕ} {L : Language.{v,w}} {X : Type u} {M : Type z} {N : Type t}

namespace Machine
variable (c : Machine g)

abbrev theory : Language.graph.Theory := @Language.completeTheory Language.graph c.code.V c.code.G.structure

theorem infinite : Infinite c.code.V := Infinite.of_injective c.code.en c.code.inj

theorem equiv (H : Type u) [Language.graph.Structure H] [H ⊨ c.theory] :
    let _ := c.code.G.structure
    H ≅[Language.graph] c.code.V := by
  let _ := c.code.G.structure
  exact elementarilyEquivalent_iff.mpr (realize_iff_of_model_completeTheory c.code.V H)

theorem complete : c.theory.IsComplete := by
  let _ := c.code.G.structure
  have := c.infinite
  exact completeTheory.isComplete _ _

theorem models_infinite (H : Type u) [Language.graph.Structure H] [H ⊨ c.theory] :
    Infinite H := by
  let _ := c.code.G.structure
  exact (c.equiv H).infinite_iff.mpr c.infinite
end Machine

/-- A formula applied to names from an arbitrary type. -/
structure Fact (L : Language.{v,w}) (X : Type u) where
  n : ℕ
  p : L.Formula (Fin n)
  x : Fin n → X

namespace Fact
abbrev form (a : Fact L X) := a.p.relabel a.x

abbrev key (j : L →ᴸ U) (a : Fact L X) : Key := ⟨a.n,j.onFormula a.p⟩

def args (a : Fact L X) (r : M) (f : X → M) : Option (Fin a.n) → M
  | none => r
  | some i => f (a.x i)

def sent (p : L.Sentence) : Fact L X :=
  ⟨0, Formula.relabel (fun e : Empty => e.elim) p, Fin.elim0⟩

theorem sent_iff [L.Structure M] (p : L.Sentence) (f : X → M) :
    (sent (X := X) p).form.Realize f ↔ M ⊨ p := by
  simp only [sent, form, Formula.realize_relabel, Sentence.Realize]
  rw [Subsingleton.elim ((f ∘ Fin.elim0) ∘ (fun e : Empty => e.elim)) (default : Empty → M)]

theorem args_map (a : Fact L X) (r : M) (f : X → M) (h : M → N) :
    h ∘ a.args r f = a.args (h r) (h ∘ f) := by
  funext i
  cases i <;> rfl
end Fact

def Claim (c : Machine g) (j : L →ᴸ U) [Language.graph.Structure M]
    (a : Fact L X) (r : M) (f : X → M) :=
  (c.code.test (a.key j)).Holds edge (a.args r f)

theorem claim_mono {c : Machine g} {j : L →ᴸ U} [Language.graph.Structure M]
    [Language.graph.Structure N] {h : M → N} (hh : Weak edge edge h)
    {a : Fact L X} {r : M} {f : X → M} (ha : Claim c j a r f) :
    Claim c j a (h r) (h ∘ f) := by
  unfold Claim at *
  rw [← Fact.args_map]
  exact Test.mono hh _ _ ha

def query (c : Machine g) (j : L →ᴸ U) (a : Fact L X) (r : N) (f : X → N) :
    Language.graph.Formula N := (c.code.test (a.key j)).formula.relabel (a.args r f)

theorem query_iff (c : Machine g) (j : L →ᴸ U) [Language.graph.Structure M]
    (a : Fact L X) (r : N) (f : X → N) (v : N → M) :
    (query c j a r f).Realize v ↔ Claim c j a (v r) (v ∘ f) := by
  rw [query,Formula.realize_relabel,Test.correct,Fact.args_map]
  rfl

theorem on_nat (L : Language.{v,w}) [Countable L.Symbols] (B : Type u)
    [L.Structure B] [Infinite B] :
    ∃ S : L.Structure ℕ, let _ := S; B ≅[L] ℕ := by
  obtain ⟨A,hA,hc⟩ := exists_elementarilyEquivalent_card_eq L B (ℵ₀ : Cardinal.{0}) le_rfl (count_bound L le_rfl)
  obtain ⟨e⟩ := Cardinal.eq.mp (hc.trans mk_nat.symm)
  let _ : L.Structure ℕ := e.inducedStructure
  exact ⟨e.inducedStructure, hA.trans (e.inducedStructureEquiv.toElementaryEmbedding.elementarilyEquivalent)⟩

/-- Every finite part of the input's diagram is present already in the base graph. -/
theorem input_finite (c : Machine g) {j : L →ᴸ U} (hj : j.Injective)
    [Countable L.Symbols] (B : Type u) [L.Structure B] [Infinite B]
    (s : Finset {a : Fact L B // a.form.Realize id}) :
    let _ := c.code.G.structure
    ∃ v : Option B → c.code.V, ∀ i ∈ s, (query c j i.val none some).Realize v := by
  classical
  let _ := c.code.G.structure
  obtain ⟨S,hS⟩ := on_nat L B
  let _ := S
  let D := Formula.iInf (fun i : s => i.val.val.form)
  obtain ⟨x,hx⟩ := transfer hS D ⟨id,Formula.realize_iInf.mpr fun i => i.val.property⟩
  let A := j.defaultExpansion ℕ
  let _ := A
  have : j.IsExpansionOn ℕ := hj.isExpansionOn_default ℕ
  let q := Formula.iInf (fun i : s => (j.onFormula i.val.val.p).relabel i.val.val.x)
  have hq : ℕ ⊨ q.exClosure := by
    refine (close_iff q).mpr ⟨x,Formula.realize_iInf.mpr fun i => ?_⟩
    rw [Formula.realize_relabel,j.realize_onFormula]
    exact Formula.realize_relabel.mp (Formula.realize_iInf.mp hx i)
  let _ := c.book.entry q.exClosure
  obtain ⟨y,hy⟩ := (close_iff q).mp (c.book.hit q.exClosure A hq)
  let v : Option B → Atom := fun o => (q.exClosure,o.elim 0 y)
  refine ⟨c.code.en ∘ v, ?_⟩
  intro i hi
  rw [query,Formula.realize_relabel,Test.correct,Function.comp_assoc]
  apply c.code.write
  change (j.onFormula i.val.p).Realize (y ∘ i.val.x)
  exact Formula.realize_relabel.mp (Formula.realize_iInf.mp hy ⟨i,hi⟩)

/-- An input is encoded inside a graph model of exactly its own size. -/
theorem encode (c : Machine g) {j : L →ᴸ U} (hj : j.Injective) [Countable L.Symbols]
    (B : Type u) [L.Structure B] [Infinite B] :
    ∃ A : Theory.ModelType.{0,0,u} c.theory, #A = #B ∧
      ∃ (r : A) (f : B → A), ∀ a : Fact L B, a.form.Realize id → Claim c j a r f := by
  let _ := c.code.G.structure
  have : Infinite c.code.V := c.infinite
  have : c.code.V ⊨ c.theory := model_completeTheory
  have hx : #(Option B) ≤ #B := by
    rw [mk_option]
    exact add_le_of_le (aleph0_le_mk B) le_rfl (one_le_aleph0.trans (aleph0_le_mk B))
  obtain ⟨A,hA,v,hv⟩ := realize_family (T := c.theory) c.code.V (#B) (aleph0_le_mk B)
    (count_bound _ (aleph0_le_mk B)) hx
    (fun i : {a : Fact L B // a.form.Realize id} => query c j i.val none some)
    (input_finite c hj B)
  exact ⟨A,hA,v none,v ∘ some,fun a h => (query_iff _ _ _ _ _ _).mp (hv ⟨a,h⟩)⟩

end LeastSpectrum

end

/-!
## One target model per graph host

For a fixed target theory we use every root at which all its sentences
are positively recorded. The finite diagram at such a root must be
consistent with the theory. Otherwise the negation of its existential
closure is also recorded, and this finite conflict transfers to the
base graph. Names at different roots are kept disjoint.
-/
noncomputable section
namespace LeastSpectrum
open FirstOrder FirstOrder.Language Cardinal
universe u v w z

variable {g : ℕ} {L : Language.{v,w}} {T : L.Theory} {M : Type z} {H : Type u}
  {c : Machine g} {j : L →ᴸ U}

def Live (c : Machine g) (j : L →ᴸ U) (M : Type z) [L.Structure M]
    [Language.graph.Structure H] (r : H) :=
  ∀ p : L.Sentence, M ⊨ p → Claim c j (Fact.sent p) r (id : H → H)

/-- In the base graph every record at a root is true in one and the same
reduct, with the same assignment of the data coordinates. -/
theorem read_query (c : Machine g) (j : L →ᴸ U) (r : H) (v : H → c.code.V)
    (a : Fact L H) :
    let _ := c.code.G.structure
    let _ := c.book.entry (c.code.de (v r)).1
    let _ := j.reduct ℕ
    (query c j a r id).Realize v → a.form.Realize (fun h => (c.code.de (v h)).2) := by
  intro _ _ _ ha
  have hex : j.IsExpansionOn ℕ := j.isExpansionOn_reduct ℕ
  have h := c.code.read (a.key j) (a.args (v r) (v ∘ id)) ((query_iff _ _ _ _ _ _).mp ha)
  rw [Fact.form,Formula.realize_relabel]
  have ht : (j.onFormula a.p).Realize ((fun h => (c.code.de (v h)).2) ∘ a.x) := h
  rw [j.realize_onFormula] at ht
  exact ht

theorem same_root [L.Structure M] [Nonempty M] [Language.graph.Structure H]
    [H ⊨ c.theory] [Nonempty H] (r : H) (hr : Live c j M r) {ι : Type*} [Finite ι]
    (a : ι → Fact L H) (ha : ∀ i, Claim c j (a i) r id) :
    ∃ x : H → M, ∀ i, (a i).form.Realize x := by
  classical
  let _ := c.code.G.structure
  have : Infinite c.code.V := c.infinite
  let D := Formula.iInf (fun i => (a i).form)
  by_contra hn
  have hneg : M ⊨ D.exClosure.not := by
    rw [Sentence.realize_not,close_iff]
    exact fun ⟨x,hx⟩ => hn ⟨x,Formula.realize_iInf.mp hx⟩
  let bad : Fact L H := Fact.sent D.exClosure.not
  let F := (query c j bad r id) ⊓ Formula.iInf (fun i => query c j (a i) r id)
  have f : F.Realize (id : H → H) := by
    refine Formula.realize_inf.mpr ⟨(query_iff _ _ _ _ _ _).mpr (hr _ hneg),
      Formula.realize_iInf.mpr fun i => ?_⟩
    exact (query_iff _ _ _ _ _ _).mpr (ha i)
  obtain ⟨v,hv⟩ := transfer (c.equiv H) F ⟨id,f⟩
  obtain ⟨hb,hpos⟩ := Formula.realize_inf.mp hv
  let _ := c.book.entry (c.code.de (v r)).1
  let _ := j.reduct ℕ
  have hno : ℕ ⊨ D.exClosure.not :=
    (Fact.sent_iff _ _).mp (read_query c j r v bad hb)
  refine (Sentence.realize_not ℕ).mp hno ((close_iff D).mpr
    ⟨fun h => (c.code.de (v h)).2,Formula.realize_iInf.mpr fun i => ?_⟩)
  exact read_query c j r v (a i) (Formula.realize_iInf.mp hpos i)

structure Request (c : Machine g) (j : L →ᴸ U) (M : Type z) [L.Structure M]
    (H : Type u) [Language.graph.Structure H] where
  root : H
  fact : Fact L H
  live : Live c j M root
  claim : Claim c j fact root id

variable [L.Structure M] [Language.graph.Structure H]

def Request.formula (a : Request c j M H) : L.Formula (H × H) :=
  a.fact.form.relabel (Prod.mk a.root)

theorem all_roots [Nonempty M] [H ⊨ c.theory] [Nonempty H]
    (s : Finset (Request c j M H)) :
    ∃ x : H × H → M, ∀ a ∈ s, a.formula.Realize x := by
  classical
  have per (r : H) : ∃ f : H → M, ∀ a ∈ s, a.root = r → a.fact.form.Realize f := by
    by_cases h : Live c j M r
    · let I := {a : s // a.val.root = r}
      obtain ⟨f,hf⟩ := same_root r h (fun i : I => i.val.val.fact) (by
        intro i
        exact Eq.mp (congrArg (fun y => Claim c j i.val.val.fact y id) i.property) i.val.val.claim)
      exact ⟨f,fun a ha he => hf ⟨⟨a,ha⟩,he⟩⟩
    · exact ⟨fun _ => Classical.choice inferInstance,
        fun a _ he => (h (he ▸ a.live)).elim⟩
  choose x hx using per
  refine ⟨Function.uncurry x,fun a ha => ?_⟩
  exact Formula.realize_relabel.mpr (hx _ a ha rfl)

/-- One simultaneous realization for all live roots. The index set of
names is just H × H, so this also works at singular cardinals. -/
theorem host_map (c : Machine g) (j : L →ᴸ U) [Countable L.Symbols] {T : L.Theory}
    (M : Type z) [L.Structure M] [Infinite M] [M ⊨ T]
    (H : Type u) [Language.graph.Structure H] [H ⊨ c.theory] :
    ∃ J : Theory.ModelType.{v,w,u} T, #J = #H ∧
      ∃ x : H × H → J, ∀ a : Request c j M H, a.formula.Realize x := by
  have : Infinite H := c.models_infinite H
  have hx : #(H × H) ≤ #H := by rw [mk_prod,lift_id,mul_eq_self (aleph0_le_mk H)]
  exact realize_family M _ (aleph0_le_mk H) (count_bound L (aleph0_le_mk H)) hx
    Request.formula all_roots

theorem decode {T : L.Theory} [M ⊨ T] [Nonempty M] (ht : T.IsComplete)
    {J : Type u} [L.Structure J] {x : H × H → J}
    (hx : ∀ a : Request c j M H, a.formula.Realize x)
    {B : Type u} [L.Structure B] [Nonempty B] [B ⊨ T]
    (r : H) (f : B → H) (hf : ∀ a : Fact L B, a.form.Realize id → Claim c j a r f) :
    Nonempty (B ↪ₑ[L] J) := by
  have live : Live c j M r := by
    intro p hp
    have hb := hf (.sent p) ((Fact.sent_iff _ _).mpr ((equiv_of_complete ht M B).realize_sentence p |>.mp hp))
    have he : (Fact.sent (X := B) p).args r f =
        (Fact.sent (X := H) p).args r id := by
      funext i
      cases i with
      | none => rfl
      | some i => exact i.elim0
    unfold Claim at *
    rw [he] at hb
    exact hb
  apply elementary_of_truth (fun b => x (r,f b))
  intro n p y hy
  let a : Fact L H := ⟨n,p,f ∘ y⟩
  have hc : Claim c j a r id := by
    have h := hf ⟨n,p,y⟩ (Formula.realize_relabel.mpr hy)
    have e : (Fact.mk n p y).args r f = a.args r id := by
      funext i
      cases i <;> rfl
    unfold Claim at *
    rw [e] at h
    exact h
  have h := hx ⟨r,a,live,hc⟩
  change ((p.relabel (f ∘ y)).relabel (Prod.mk r)).Realize x at h
  rw [Formula.realize_relabel, Formula.realize_relabel] at h
  exact h

end LeastSpectrum

end

/-!
## Graph restrictions in all models

A cycle in a model has a finite weak copy in the original graph. We
bound the extended girth so that acyclic graphs have the usual value
infinity. The degree bound is stated for arbitrary subsets of the
neighbours inside each nonempty finite vertex set, hence applies also
when edges are discarded.
-/
noncomputable section
namespace LeastSpectrum
open Test FirstOrder FirstOrder.Language SimpleGraph
universe u v
variable {V : Type u} {W : Type v} {α : Type} {g : ℕ}

def pattern [Finite α] (R : Rel α) : Test α :=
  .both (.each fun p : {p : α × α // p.1 ≠ p.2} => .diff p.val.1 p.val.2)
    (.each fun p : {p : α × α // R p.1 p.2} => .arc p.val.1 p.val.2)

theorem pattern_iff [Finite α] (R : Rel α) (S : Rel V) (x : α → V) :
    (pattern R).Holds S x ↔ Weak R S x := by
  simp only [pattern,Holds]
  constructor
  · rintro ⟨d,e⟩
    exact ⟨fun i j he => Classical.byContradiction fun hn => d ⟨(i,j),hn⟩ he,
      fun i j h => e ⟨(i,j),h⟩⟩
  · intro h
    exact ⟨fun p => h.inj.ne p.property,fun p => h.map p.property⟩

theorem finite_copy [Language.graph.Structure V] [Language.graph.Structure W]
    [Nonempty V] [Nonempty W] (h : V ≅[Language.graph] W)
    [Finite α] {R : Rel α} {x : α → V} (hx : Weak R edge x) :
    ∃ y : α → W, Weak R edge y := by
  obtain ⟨y,hy⟩ := transfer h (pattern R).formula
    ⟨x,(Test.correct _ _).mpr ((pattern_iff _ _ _).mpr hx)⟩
  exact ⟨y,(pattern_iff _ _ _).mp ((Test.correct _ _).mp hy)⟩

theorem cycle_bound {S : Rel V} (hs : Large S g) {n : ℕ} (hn : 2 < n)
    {f : Fin n → V} (h : Weak (cycleGraph n).Adj S f) : g ≤ n := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3,by omega⟩
  let s := Finset.univ.image f
  have ht : Thick S s := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have d : 1 < ((cycleGraph (k+3)).neighborFinset i).card := by
      rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
      decide
    obtain ⟨a,ha,b,hb,e⟩ := Finset.one_lt_card.mp d
    exact ⟨f a,Finset.mem_image_of_mem f (Finset.mem_univ _),
      f b,Finset.mem_image_of_mem f (Finset.mem_univ _),h.inj.ne e,
      h.map ((mem_neighborFinset _ _ _).mp ha),h.map ((mem_neighborFinset _ _ _).mp hb)⟩
  have hi := hs s (Finset.image_nonempty.mpr Finset.univ_nonempty) ht
  simpa only [s,Finset.card_image_of_injective _ h.inj,Finset.card_univ,Fintype.card_fin] using hi

def denseEdge : Test Bool :=
  .both (.arc false true) (.both (star (peel 0) 3 false) (star (peel 0) 3 true))

theorem dense_spec {X : Type*} [Language.graph.Structure X] (x : Bool → X) :
    denseEdge.formula.Realize x ↔ edge (x false) (x true) ∧
      High edge 3 (x false) ∧ High edge 3 (x true) := by
  rw [Test.correct]
  simp only [denseEdge,Holds,star_spec,peel_interp,Function.iterate_zero_apply]

theorem sparse_transfer [Language.graph.Structure V] [Language.graph.Structure W]
    [Nonempty V] [Nonempty W] (h : V ≅[Language.graph] W)
    (hs : Sparse (edge (V := W))) : Sparse (edge (V := V)) := by
  intro a d e ha hd
  obtain ⟨x,hx⟩ := transfer h denseEdge.formula
    ⟨fun i => if i then d else a,(dense_spec (fun i => if i then d else a)).mpr ⟨e,ha,hd⟩⟩
  obtain ⟨e',h1,h2⟩ := (dense_spec x).mp hx
  exact hs e' h1 h2

def TwoDegenerate (R : Rel V) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ x ∈ s, ∀ t : Finset V, t ⊆ s →
    (∀ y ∈ t, R x y) → t.card ≤ 2

theorem degenerate {R : Rel V} (h : Sparse R) : TwoDegenerate R := by
  intro s hn
  by_cases hlow : ∃ x ∈ s, ¬High R 3 x
  · obtain ⟨x,hx,hl⟩ := hlow
    refine ⟨x,hx,fun t _ ht => ?_⟩
    by_contra! hbig
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := t)
      (by rw [Fintype.card_fin, Fintype.card_coe]; omega)
    exact hl ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i => ht _ (e i).property⟩
  · push Not at hlow
    obtain ⟨x,hx⟩ := hn
    refine ⟨x,hx,fun t ts ht => ?_⟩
    have : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
      h (ht y hy) (hlow x hx) (hlow y (ts hy))
    simp [this]

/-- Every model, in any universe, is a simple graph with the stated girth bound and degree restrictions. -/
theorem restrictions (c : Machine g) (H : Type u) [Language.graph.Structure H]
    [H ⊨ c.theory] :
    ∃ _ : H ⊨ Theory.simpleGraph,
      (g : ℕ∞) ≤ (simpleGraphOfStructure H).egirth ∧
      Sparse (edge (V := H)) ∧ TwoDegenerate (edge (V := H)) := by
  let _ := c.code.G.structure
  have : Infinite H := c.models_infinite H
  have : Infinite c.code.V := c.infinite
  have simple : H ⊨ Theory.simpleGraph := (c.equiv H).theory_model_iff.mpr (simpleGraph_model c.code.G)
  have hs := sparse_transfer (c.equiv H) c.code.sparse
  refine ⟨simple,le_egirth.mpr ?_,hs,degenerate hs⟩
  intro a p hp
  obtain ⟨e⟩ := (cycleGraph_isContained_iff hp.three_le_length).mpr ⟨a,p,hp,rfl⟩
  have hw : Weak (cycleGraph p.length).Adj edge e.toHom :=
    ⟨e.injective,fun _ _ h => e.toHom.map_adj h⟩
  obtain ⟨_,h⟩ := finite_copy (c.equiv H) hw
  exact ENat.natCast_le_natCast.mpr (cycle_bound c.code.large hp.three_le_length h)
end LeastSpectrum

end

/-!
## Universality numbers and spectra

Models in the source and target have their indicated cardinalities.
All hosts are models of the theory under consideration. Repetitions in
an indexed family are harmless. We prove that the sets whose infima we
use are nonempty and that each infimum is attained.
-/
noncomputable section
namespace LeastSpectrum
open FirstOrder FirstOrder.Language Cardinal
universe u v w

variable {L : Language.{v,w}} {T : L.Theory} {g : ℕ} {κ μ : Cardinal.{u}}

/-- Countable complete theories with an infinite model. -/
def Eligible (T : L.Theory) : Prop :=
  Countable L.Symbols ∧ T.IsComplete ∧ ∃ M : Theory.ModelType.{v,w,max v w} T, Infinite M

def elem (A B : Theory.ModelType.{v,w,u} T) := Nonempty (A ↪ₑ[L] B)
def induced {S : Language.graph.Theory} (A B : Theory.ModelType.{0,0,u} S) :=
  Nonempty (A ↪[Language.graph] B)
def weak {S : Language.graph.Theory} (A B : Theory.ModelType.{0,0,u} S) :=
  ∃ f : A → B, Weak edge edge f

abbrev Comparison (T : L.Theory) := Theory.ModelType.{v,w,u} T → Theory.ModelType.{v,w,u} T → Prop

def Covers (T : L.Theory) (κ μ : Cardinal.{u}) (R : Comparison.{u,v,w} T) (I : Type u) : Prop :=
  ∃ F : I → Theory.ModelType.{v,w,u} T, (∀ i, #(F i) = μ) ∧
    ∀ B : Theory.ModelType.{v,w,u} T, #B = κ → ∃ i, R B (F i)

def sizes (T : L.Theory) (κ μ : Cardinal.{u}) (R : Comparison.{u,v,w} T) : Set Cardinal.{u} :=
  {χ | ∃ I : Type u, #I = χ ∧ Covers T κ μ R I}

def number (T : L.Theory) (κ μ : Cardinal.{u}) (R : Comparison.{u,v,w} T) : Cardinal.{u} :=
  sInf (sizes T κ μ R)

abbrev univ (T : L.Theory) (κ μ : Cardinal.{u}) := number T κ μ elem

def spectrum (T : L.Theory) : Set Cardinal.{u} := {κ | ℵ₀ ≤ κ ∧ univ T κ κ = 1}

theorem Covers.weaken {I : Type u} {R S : Comparison.{u,v,w} T}
    (h : Covers T κ μ R I) (imp : ∀ A B, R A B → S A B) : Covers T κ μ S I := by
  obtain ⟨F,hF,h⟩ := h
  refine ⟨F,hF,fun B hb => ?_⟩
  obtain ⟨i,hi⟩ := h B hb
  exact ⟨i,imp _ _ hi⟩

theorem from_induced {S : Language.graph.Theory} (A B : Theory.ModelType.{0,0,u} S) :
    induced A B → weak A B := by
  rintro ⟨f⟩
  refine ⟨f,f.injective,?_⟩
  intro x y he
  have h := (f.map_rel adj ![x,y]).mpr he
  have e : f ∘ ![x,y] = ![f x,f y] := by ext i; fin_cases i <;> rfl
  rw [e] at h
  exact h

theorem from_elem {S : Language.graph.Theory} (A B : Theory.ModelType.{0,0,u} S) :
    elem A B → induced A B := fun h => h.map ElementaryEmbedding.toEmbedding

theorem Eligible.exists_size (h : Eligible T) (hk : ℵ₀ ≤ κ) :
    ∃ B : Theory.ModelType.{v,w,u} T, #B = κ := by
  have := h.1
  exact Theory.exists_model_card_eq h.2.2 κ hk (count_bound L hk)

theorem Machine.eligible (c : Machine g) : Eligible c.theory := by
  let _ := c.code.G.structure
  have : Infinite c.code.V := c.infinite
  have : c.code.V ⊨ c.theory := model_completeTheory
  exact ⟨inferInstance,c.complete,Theory.ModelType.of _ c.code.V,c.infinite⟩

/-- An elementary cover always exists in a small language. Extend one
representative of each structure on the fixed source domain. -/
theorem canonical_cover {K : Language.{0,0}} (S : K.Theory) [Countable K.Symbols]
    (hk : ℵ₀ ≤ κ) (hm : κ ≤ μ) :
    #{a : K.Structure κ.out // @Theory.Model K κ.out a S} ∈ sizes S κ μ elem := by
  classical
  have : Infinite κ.out := Cardinal.infinite_iff.mpr (by rw [mk_out]; exact hk)
  let I := {a : K.Structure κ.out // @Theory.Model K κ.out a S}
  let A : I → Theory.ModelType.{0,0,u} S := fun i =>
    @Theory.ModelType.of K S κ.out i.val i.property inferInstance
  have extend (i : I) : ∃ B : Theory.ModelType.{0,0,u} S, #B = μ ∧ elem (A i) B := by
    have hcard : #(A i) = κ := mk_out κ
    have : Infinite (A i) := Cardinal.infinite_iff.mpr (hcard ▸ hk)
    obtain ⟨B,⟨e⟩,hB⟩ := exists_elementaryEmbedding_card_eq_of_ge K (A i) μ
      (count_bound K (hk.trans hm)) (by rw [lift_id,lift_id,hcard]; exact hm)
    have : Nonempty B := e.elementarilyEquivalent.nonempty
    exact ⟨(e.elementarilyEquivalent.theory_model (T := S)).bundled,hB,⟨e⟩⟩
  choose F hF he using extend
  refine ⟨I,rfl,F,hF,?_⟩
  intro B hB
  obtain ⟨e⟩ := Cardinal.eq.mp (hB.trans (mk_out κ).symm)
  let D := Theory.ModelType.equivInduced (T := S) (M := B) e
  let i : I := ⟨D.struc,D.is_model⟩
  let _ : K.Structure κ.out := e.inducedStructure
  have u : B ↪ₑ[K] (A i) := e.inducedStructureEquiv.toElementaryEmbedding
  exact ⟨i,⟨(he i).some.comp u⟩⟩

theorem small_cover {K : Language.{0,0}} (S : K.Theory) [Countable K.Symbols]
    (hk : ℵ₀ ≤ κ) (hm : κ ≤ μ) : (sizes S κ μ elem).Nonempty :=
  ⟨_,canonical_cover S hk hm⟩

/-- Equation (5). The input map is independent of the host and the host
map is independent of the input. Both preserve the exact cardinality. -/
theorem reduction_maps (c : Machine g) (ht : Eligible T) :
    ∃ (C : Theory.ModelType.{v,w,u} T → Theory.ModelType.{0,0,u} c.theory)
      (J : Theory.ModelType.{0,0,u} c.theory → Theory.ModelType.{v,w,u} T),
      (∀ B, #(C B) = #B) ∧ (∀ H, #(J H) = #H) ∧
      ∀ B H, weak (C B) H → elem B (J H) := by
  obtain ⟨hc,ht,M,hM⟩ := ht
  obtain ⟨j,hj⟩ := rename L
  have inf (B : Theory.ModelType.{v,w,u} T) : Infinite B :=
    (equiv_of_complete ht M B).infinite_iff.mp hM
  choose C hC r f hf using fun B : Theory.ModelType.{v,w,u} T => by
    have := inf B
    exact encode c hj B
  choose J hJ x hx using fun H : Theory.ModelType.{0,0,u} c.theory =>
    host_map (T := T) c j M H
  refine ⟨C,J,hC,hJ,?_⟩
  rintro B H ⟨d,hd⟩
  exact decode ht (hx H) (d (r B)) (d ∘ f B) (fun a ha => claim_mono hd (hf B a ha))

/-- The reduction is performed on the very same index type I. -/
theorem reduce (c : Machine g) (ht : Eligible T)
    {I : Type u} (h : Covers c.theory κ μ weak I) : Covers T κ μ elem I := by
  obtain ⟨C,J,hC,hJ,d⟩ := reduction_maps.{u} c ht
  obtain ⟨F,hF,hcov⟩ := h
  refine ⟨J ∘ F,fun i => (hJ (F i)).trans (hF i),?_⟩
  intro B hB
  obtain ⟨i,hi⟩ := hcov (C B) ((hC B).trans hB)
  exact ⟨i,d B (F i) hi⟩

theorem sizes_weaken {R S : Comparison.{u,v,w} T}
    (imp : ∀ A B, R A B → S A B) : sizes T κ μ R ⊆ sizes T κ μ S := by
  rintro χ ⟨I,hI,h⟩
  exact ⟨I,hI,h.weaken imp⟩

theorem sizes_reduce (c : Machine g) (ht : Eligible T) :
    sizes c.theory κ μ weak ⊆ sizes T κ μ elem := by
  rintro χ ⟨I,hI,h⟩
  exact ⟨I,hI,reduce c ht h⟩

theorem size_attained (ht : Eligible T) (hk : ℵ₀ ≤ κ) (hm : κ ≤ μ) :
    univ T κ μ ∈ sizes T κ μ elem := by
  let c := from_catalogue catalogue 3
  apply csInf_mem
  exact (((small_cover c.theory hk hm).mono (sizes_weaken from_elem)).mono
    (sizes_weaken from_induced)).mono (sizes_reduce c ht)

theorem univ_pos (ht : Eligible T) (hk : ℵ₀ ≤ κ) (hm : κ ≤ μ) : 1 ≤ univ T κ μ := by
  obtain ⟨I,e,F,_,hF⟩ := size_attained ht hk hm
  obtain ⟨B,hB⟩ := ht.exists_size hk
  obtain ⟨i,_⟩ := hF B hB
  have : Nonempty I := ⟨i⟩
  rw [← e]
  exact Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero I)

theorem comparison (c : Machine g) (ht : Eligible T) (hk : ℵ₀ ≤ κ) (hm : κ ≤ μ) :
    univ T κ μ ≤ number c.theory κ μ weak := by
  have h := ((small_cover c.theory hk hm).mono (sizes_weaken from_elem)).mono
    (sizes_weaken from_induced)
  exact csInf_le' (sizes_reduce c ht (csInf_mem h))

theorem equalities (c : Machine g) (hk : ℵ₀ ≤ κ) (hm : κ ≤ μ) :
    number c.theory κ μ weak = number c.theory κ μ induced ∧
    number c.theory κ μ induced = univ c.theory κ μ := by
  have e := small_cover c.theory hk hm
  have i := e.mono (sizes_weaken from_elem)
  have hw : number c.theory κ μ weak ≤ number c.theory κ μ induced :=
    csInf_le' (sizes_weaken from_induced (csInf_mem i))
  have hi : number c.theory κ μ induced ≤ univ c.theory κ μ :=
    csInf_le' (sizes_weaken from_elem (csInf_mem e))
  have he := comparison c c.eligible hk hm
  exact ⟨le_antisymm hw (hi.trans he),le_antisymm hi (he.trans hw)⟩

theorem maximal (c : Machine g) (ht : Eligible T) (hk : ℵ₀ ≤ κ) (hm : κ ≤ μ) :
    univ T κ μ ≤ univ c.theory κ μ := by
  obtain ⟨a,b⟩ := equalities c hk hm
  exact (comparison c ht hk hm).trans (a.trans b).le

theorem least (c : Machine g) (ht : Eligible T) :
    spectrum.{u} c.theory ⊆ spectrum T := by
  rintro κ ⟨hk,e⟩
  exact ⟨hk,le_antisymm ((maximal c ht hk le_rfl).trans e.le) (univ_pos ht hk le_rfl)⟩

end LeastSpectrum

end

/-!
## Theorem 1. A graph theory with maximal universality numbers

The same complete theory of graphs works for all infinite pairs of sizes.
We also state the reduction for an arbitrary index type and arbitrary
universes of function symbols and relation symbols.
-/
noncomputable section
namespace LeastSpectrum
open FirstOrder FirstOrder.Language Cardinal
universe u v w

def values (κ μ : Cardinal.{u}) : Set Cardinal.{u} :=
  {χ | ∃ (L : Language.{0,0}) (T : L.Theory), Eligible T ∧ univ T κ μ = χ}

def commonSpectrum : Set Cardinal.{u} :=
  {κ | ∀ (L : Language.{0,0}) (T : L.Theory), Eligible T → κ ∈ spectrum T}

def GraphBounds (S : Language.graph.Theory) (g : ℕ) : Prop :=
  ∀ (H : Type u) [Language.graph.Structure H] [H ⊨ S],
    ∃ _ : H ⊨ Theory.simpleGraph,
      (g : ℕ∞) ≤ (simpleGraphOfStructure H).egirth ∧
      Sparse (edge (V := H)) ∧ TwoDegenerate (edge (V := H))

/-- The witness depends only on g, even at the level of definitions. -/
def witness (g : ℕ) : Machine g := from_catalogue catalogue g
abbrev graphTheory (g : ℕ) := (witness g).theory

/-- The comparison uses only the sentence condition of the catalogue and
the stated properties of its graph encoding. It holds for every such choice. -/
theorem catalogue_comparison {g : ℕ} (c : Machine g) :
    let S := c.theory
    Eligible S ∧ GraphBounds.{u} S g ∧
      (∀ κ μ : Cardinal.{u}, ℵ₀ ≤ κ → κ ≤ μ →
        number S κ μ weak = number S κ μ induced ∧
        number S κ μ induced = univ S κ μ ∧
        IsGreatest (values κ μ) (univ S κ μ)) ∧
      spectrum.{u} S = commonSpectrum := by
  refine ⟨c.eligible,fun H _ _ => restrictions c H,?_,?_⟩
  · intro κ μ hk hm
    obtain ⟨a,b⟩ := equalities c hk hm
    refine ⟨a,b,⟨Language.graph,c.theory,c.eligible,rfl⟩,?_⟩
    rintro χ ⟨L,T,ht,rfl⟩
    exact maximal c ht hk hm
  · ext κ
    exact ⟨fun h _ _ ht => least c ht h,fun h => h _ c.theory c.eligible⟩

/-- All conclusions hold simultaneously for the fixed witness. -/
theorem graph_spec (g : ℕ) :
    let S := graphTheory g
    Eligible S ∧ GraphBounds.{u} S g ∧
      (∀ κ μ : Cardinal.{u}, ℵ₀ ≤ κ → κ ≤ μ →
        number S κ μ weak = number S κ μ induced ∧
        number S κ μ induced = univ S κ μ ∧
        IsGreatest (values κ μ) (univ S κ μ)) ∧
      spectrum.{u} S = commonSpectrum :=
  catalogue_comparison (witness g)

/-- Theorem 1, including equations (1) and (2). In fact the argument
works also for the vacuous lower bounds below three. -/
theorem theorem1 (g : ℕ) :
    ∃ S : Language.graph.Theory, Eligible S ∧ GraphBounds.{u} S g ∧
      (∀ κ μ : Cardinal.{u}, ℵ₀ ≤ κ → κ ≤ μ →
        number S κ μ weak = number S κ μ induced ∧
        number S κ μ induced = univ S κ μ ∧
        IsGreatest (values κ μ) (univ S κ μ)) ∧
      spectrum.{u} S = commonSpectrum :=
  ⟨graphTheory g,graph_spec g⟩

theorem same_index (g : ℕ) {L : Language.{v,w}} {T : L.Theory} (ht : Eligible T)
    {κ μ : Cardinal.{u}} {I : Type u} :
    Covers (graphTheory g) κ μ weak I → Covers T κ μ elem I :=
  reduce (witness g) ht

theorem least_spectrum (g : ℕ) {L : Language.{v,w}} {T : L.Theory} (ht : Eligible T) :
    spectrum.{u} (graphTheory g) ⊆ spectrum T := least (witness g) ht

/-- The definition by the cardinal number agrees with the single-host form. -/
theorem spectrum_iff {L : Language.{v,w}} {T : L.Theory} (ht : Eligible T)
    {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) :
    κ ∈ spectrum T ↔ ∃ J : Theory.ModelType.{v,w,u} T, #J = κ ∧
      ∀ B : Theory.ModelType.{v,w,u} T, #B = κ → elem B J := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨I,hI,F,hF,hcov⟩ := size_attained ht hk le_rfl
    obtain ⟨e⟩ := Cardinal.eq.mp ((hI.trans h).trans (mk_punit.{u}).symm)
    refine ⟨F (e.symm PUnit.unit),hF _,fun B hB => ?_⟩
    obtain ⟨i,hi⟩ := hcov B hB
    rwa [show e.symm PUnit.unit = i from e.injective (Subsingleton.elim _ _)]
  · rintro ⟨J,hJ,hcov⟩
    refine ⟨hk,le_antisymm (csInf_le' ?_) (univ_pos ht hk le_rfl)⟩
    exact ⟨PUnit,mk_punit,fun _ => J,fun _ => hJ,fun B hB => ⟨PUnit.unit,hcov B hB⟩⟩
end LeastSpectrum

end

/-!
## Disjoint sums and their class structures

This part of the development concerns Theorem 4. A chart describes a
partition of a structure, with a precise identification of every fibre
with its local structure. We build charts both for explicit sums and
for arbitrary structures satisfying the partition axioms.
-/
noncomputable section
namespace LeastSpectrum.Sums
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u

abbrev Plus (L : Language.{u,u}) := L.sum Language.graph
def Positive (L : Language.{u,u}) : Prop := ∀ {n}, L.Relations n → 0 < n
variable {L : Language.{u,u}} {B D : Type u} {n : ℕ}

abbrev loc (R : L.Relations n) : (Plus L).Relations n := Sum.inl R
abbrev E (L : Language.{u,u}) : (Plus L).Relations 2 := Sum.inr adj
def same (L : Language.{u,u}) [ (Plus L).Structure B ] (a b : B) :=
  RelMap (E L) ![a,b]

structure Chart (L : Language.{u,u}) (B : Type u) [(Plus L).Structure B] where
  I : Type u
  X : I → Type u
  [str : ∀ i, L.Structure (X i)]
  [ne : ∀ i, Nonempty (X i)]
  idx : B → I
  inc : ∀ i, X i → B
  inj : ∀ i, Function.Injective (inc i)
  index : ∀ i x, idx (inc i x) = i
  onto : ∀ i b, idx b = i → ∃ x, inc i x = b
  eqv : ∀ x y, same L x y ↔ idx x = idx y
  internal : ∀ {n} (R : L.Relations n) i (a : Fin n → X i),
    RelMap (loc R) (inc i ∘ a) ↔ RelMap R a
  together : ∀ {n} (R : L.Relations n) (a : Fin n → B),
    RelMap (loc R) a → ∀ i j, idx (a i) = idx (a j)

attribute [instance] Chart.str Chart.ne

namespace Chart
variable [(Plus L).Structure B] (C : Chart L B)
def rep (i : C.I) := C.inc i (Classical.choice (C.ne i))
@[simp] theorem idx_rep (i : C.I) : C.idx (C.rep i) = i := C.index _ _
def proj (i : C.I) : B → C.X i := Function.invFun (C.inc i)
@[simp] theorem proj_inc (i : C.I) (x : C.X i) : C.proj i (C.inc i x) = x :=
  Function.leftInverse_invFun (C.inj i) x
theorem inc_proj {b : B} {i : C.I} (e : C.idx b = i) : C.inc i (C.proj i b) = b := by
  obtain ⟨x,rfl⟩ := C.onto _ _ e
  rw [proj_inc]
theorem same_iff (x : Fin 2 → B) : RelMap (E L) x ↔ C.idx (x 0) = C.idx (x 1) := by
  have he : ![x 0,x 1] = x := by ext i; fin_cases i <;> rfl
  have := C.eqv (x 0) (x 1)
  unfold same at this
  rwa [he] at this

theorem size_index : #C.I ≤ #B :=
  Cardinal.mk_le_of_injective (f := C.rep) (Function.LeftInverse.injective C.idx_rep)
theorem size_class (i : C.I) : #(C.X i) ≤ #B := Cardinal.mk_le_of_injective (C.inj i)
end Chart

/-- Richness of a sum over a background theory. -/
def Possible (A : L.Theory) (p : L.Sentence) :=
  ∃ M : Theory.ModelType.{u,u,u} A, M ⊨ p

structure Dense (A : L.Theory) [(Plus L).Structure B] (C : Chart L B) : Prop where
  models : ∀ i, C.X i ⊨ A
  fresh : ∀ (p : L.Sentence), Possible A p → ∀ s : Finset C.I, ∃ i ∉ s, C.X i ⊨ p

variable [L.IsRelational]

/-- A direct disjoint union of nonempty models. -/
abbrev Family (A : L.Theory) (I : Type u) := I → Theory.ModelType.{u,u,u} A
variable {A : L.Theory} {I : Type u} (F : Family A I)
abbrev Total (F : Family A I) := Σ i, (F i).Carrier

@[instance_reducible] def sumStructure : (Plus L).Structure (Total F) where
  funMap := by intro n f; exact isEmptyElim f
  RelMap {n} R a := match n,R,a with
    | _, Sum.inl R, a => ∃ i, ∃ x : _ → F i, a = Sigma.mk i ∘ x ∧ RelMap R x
    | 2, Sum.inr .adj, a => (a 0).1 = (a 1).1

def sumChart (hp : Positive L) :
    let _ := sumStructure F
    Chart L (Total F) := by
  let _ := sumStructure F
  refine { I := I, X := fun i => (F i).Carrier, str := fun i => (F i).struc, ne := fun i => (F i).nonempty'
           idx := fun b => b.1, inc := fun i x => (⟨i,x⟩ : Total F)
           inj := fun i => @sigma_mk_injective I (fun i => (F i).Carrier) i, index := fun _ _ => rfl
           onto := ?_, eqv := fun x y => Iff.rfl, internal := ?_, together := ?_ }
  · rintro i ⟨j,x⟩ e
    change j = i at e
    subst i
    exact ⟨x,rfl⟩
  · intro n R i a
    change (∃ j, ∃ x : Fin n → F j, @Sigma.mk I (fun t => (F t).Carrier) i ∘ a = @Sigma.mk I (fun t => (F t).Carrier) j ∘ x ∧ RelMap R x) ↔ RelMap R a
    constructor
    · rintro ⟨j,x,e,hx⟩
      have : i = j := congrArg Sigma.fst (congrFun e ⟨0,hp R⟩)
      subst j
      have ha : a = x := funext fun k => @sigma_mk_injective I (fun t => (F t).Carrier) i _ _ (congrFun e k)
      rwa [ha]
    · exact fun h => ⟨i,a,rfl,h⟩
  · intro n R a h
    change ∃ j, ∃ x : Fin n → F j, a = Sigma.mk j ∘ x ∧ RelMap R x at h
    obtain ⟨j,x,rfl,_⟩ := h
    exact fun _ _ => rfl

variable [(Plus L).Structure B] [(Plus L).Structure D]

structure Partitioned (L : Language.{u,u}) (B : Type u) [(Plus L).Structure B] : Prop where
  equiv : Equivalence (same L (B := B))
  intra : ∀ {n} (R : L.Relations n) (a : Fin n → B),
    RelMap (loc R) a → ∀ i j, same L (a i) (a j)

omit [L.IsRelational] in
theorem Chart.partitioned (C : Chart L B) : Partitioned L B where
  equiv := ⟨fun _ => (C.eqv _ _).mpr rfl,fun h => (C.eqv _ _).mpr ((C.eqv _ _).mp h).symm,
    fun h k => (C.eqv _ _).mpr (((C.eqv _ _).mp h).trans ((C.eqv _ _).mp k))⟩
  intra := fun R a h i j => (C.eqv _ _).mpr (C.together R a h i j)

omit [L.IsRelational] in
/-- Universally quantified formula transfer, allowing an arbitrary
type of names (only finitely many can occur). -/
theorem universal [Nonempty B] [Nonempty D] (h : B ≅[Plus L] D) {α : Type*}
    (p : (Plus L).Formula α) (hx : ∀ x : α → B, p.Realize x) :
    ∀ y : α → D, p.Realize y := by
  intro y
  by_contra hn
  obtain ⟨x,he⟩ := transfer h.symm p.not ⟨y,Formula.realize_not.mpr hn⟩
  exact Formula.realize_not.mp he (hx x)

omit [L.IsRelational] in
theorem Partitioned.transfer [Nonempty B] [Nonempty D] (q : Partitioned L B)
    (h : B ≅[Plus L] D) : Partitioned L D := by
  have r : B ⊨ (E L).reflexive := Relations.realize_reflexive.mpr ⟨q.equiv.refl⟩
  have s : B ⊨ (E L).symmetric := Relations.realize_symmetric.mpr ⟨fun _ _ => q.equiv.symm⟩
  have t : B ⊨ (E L).transitive := Relations.realize_transitive.mpr ⟨fun _ _ _ => q.equiv.trans⟩
  refine ⟨⟨(Relations.realize_reflexive.mp ((h.realize_sentence _).mp r)).refl,
    fun {_ _} => (Relations.realize_symmetric.mp ((h.realize_sentence _).mp s)).symm _ _,
    fun {_ _ _} => (Relations.realize_transitive.mp ((h.realize_sentence _).mp t)).trans _ _ _⟩,?_⟩
  intro n R a ha i j
  let p := ((loc R).formula var).imp ((E L).formula₂ (var i) (var j))
  have h' := universal h p (by
    intro x
    simp only [p,Formula.realize_imp,Formula.realize_rel,Formula.realize_rel₂,Term.realize_var]
    exact fun hx => q.intra R x hx i j) a
  simp only [p,Formula.realize_imp,Formula.realize_rel,Formula.realize_rel₂,Term.realize_var] at h'
  exact h' ha

def split (q : Partitioned L B) : Chart L B := by
  let s : Setoid B := ⟨same L,q.equiv⟩
  let I := Quotient s
  let k := Quotient.mk s
  let X := fun i : I => {b : B // k b = i}
  let str : ∀ i, L.Structure (X i) := fun _ => {
    RelMap := fun R a => RelMap (loc R) (Subtype.val ∘ a) }
  let ne : ∀ i, Nonempty (X i) := fun i => ⟨⟨i.out,i.out_eq⟩⟩
  exact { I := I, X := X, str := str, ne := ne, idx := k, inc := fun _ => Subtype.val
          inj := fun _ => Subtype.val_injective, index := fun _ x => x.property
          onto := fun _ b hb => ⟨⟨b,hb⟩,rfl⟩
          eqv := fun _ _ => ⟨Quotient.sound (s := s),Quotient.exact (s := s)⟩
          internal := fun _ _ _ => Iff.rfl
          together := fun R a ha i j => Quotient.sound (s := s) (q.intra R a ha i j) }

end LeastSpectrum.Sums

end

/-!
## Relativization to one equivalence class

Relativization guards each quantifier by E with a new free parameter.
This transfers the local theory and abundance of classes to every
elementarily equivalent structure, and restricts an elementary embedding
to an elementary embedding of the specified class.
-/
noncomputable section
namespace LeastSpectrum.Sums
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v
variable {L : Language.{u,u}} {α : Type v} {B D : Type u} {n : ℕ}

def name [L.IsRelational] : L.Term α → α
  | .var a => a
  | .func f _ => isEmptyElim f

theorem name_eval {B : Type*} [L.IsRelational] [L.Structure B] (t : L.Term α) (x : α → B) :
    t.realize x = x (name t) := by
  cases t with
  | var => rfl
  | func f _ => exact isEmptyElim f

def arg (r : B) (x : α → B) (i : Option α) := i.elim r x

variable [L.IsRelational]
def raiseTerm (t : L.Term (α ⊕ Fin n)) : (Plus L).Term (Option α ⊕ Fin n) :=
  var (Sum.map some id (name t))

def restrictF : {n : ℕ} → L.BoundedFormula α n → (Plus L).BoundedFormula (Option α) n
  | _, .falsum => .falsum
  | _, .equal x y => .equal (raiseTerm x) (raiseTerm y)
  | _, .rel R ts => .rel (loc R) (raiseTerm ∘ ts)
  | _, .imp p q => .imp (restrictF p) (restrictF q)
  | n, .all p => .all (.imp ((E L).boundedFormula₂ (var (.inl none)) (var (.inr (Fin.last n))))
      (restrictF p))

variable [(Plus L).Structure B] [(Plus L).Structure D] (C : Chart L B) (K : Chart L D)

theorem raise_eval (i : C.I) (x : α → C.X i) (y : Fin n → C.X i) (r : B)
    (t : L.Term (α ⊕ Fin n)) :
    (raiseTerm t).realize (Sum.elim (arg r (C.inc i ∘ x)) (C.inc i ∘ y)) =
      C.inc i (t.realize (Sum.elim x y)) := by
  rw [name_eval t]
  unfold raiseTerm
  cases name t <;> rfl

theorem restrict_eval {i : C.I} {r : B} (hr : C.idx r = i)
    (p : L.BoundedFormula α n) (x : α → C.X i) (y : Fin n → C.X i) :
    (restrictF p).Realize (arg r (C.inc i ∘ x)) (C.inc i ∘ y) ↔ p.Realize x y := by
  induction p with
  | falsum => rfl
  | equal a b =>
    simp only [restrictF,BoundedFormula.Realize,raise_eval,C.inj i |>.eq_iff]
  | rel R ts =>
    simp only [restrictF,BoundedFormula.Realize,Function.comp_apply,raise_eval]
    exact C.internal R i _
  | imp p q ip iq =>
    simp only [restrictF,BoundedFormula.Realize,ip,iq]
  | all p ih =>
    rw [restrictF,BoundedFormula.Realize,BoundedFormula.Realize]
    simp only [BoundedFormula.realize_imp,BoundedFormula.realize_rel₂,
      Term.realize_var,Sum.elim_inl,Sum.elim_inr,Fin.snoc_last]
    constructor
    · intro h a
      apply (ih (Fin.snoc y a)).mp
      rw [Fin.comp_snoc]
      exact h (C.inc i a) ((C.eqv _ _).mpr (hr.trans (C.index i a).symm))
    · intro h b hb
      obtain ⟨a,rfl⟩ := C.onto i b (((C.eqv _ _).mp hb).symm.trans hr)
      rw [← Fin.comp_snoc]
      exact (ih _).mpr (h a)

theorem restrict_formula {i : C.I} {r : B} (hr : C.idx r = i)
    (p : L.Formula α) (x : α → C.X i) :
    Formula.Realize (restrictF p) (arg r (C.inc i ∘ x)) ↔ p.Realize x := by
  have := restrict_eval C hr p x default
  rwa [Subsingleton.elim (C.inc i ∘ (default : Fin 0 → C.X i)) default] at this

def here (p : L.Sentence) : (Plus L).Formula Unit := Formula.relabel (fun _ => ()) (restrictF p)

theorem here_iff (p : L.Sentence) (v : Unit → B) :
    (here p).Realize v ↔ C.X (C.idx (v ())) ⊨ p := by
  rw [here,Formula.realize_relabel,Sentence.Realize,← restrict_formula C (r := v ()) rfl]
  have e : v ∘ (fun _ : Option Empty => ()) =
      arg (v ()) (C.inc (C.idx (v ())) ∘ (default : Empty → _)) := by
    funext a
    cases a with
    | none => rfl
    | some a => exact a.elim
  rw [e]

def outside (α : Type v) [Finite α] (p : L.Sentence) : (Plus L).Formula α :=
  Formula.iExs Unit (((here p).relabel (Sum.inr : Unit → α ⊕ Unit)) ⊓
    Formula.iInf (fun i : α => ((E L).formula₂ (var (.inl i)) (var (.inr ()))).not))

theorem outside_iff [Finite α] (p : L.Sentence) (v : α → B) :
    (outside α p).Realize v ↔ ∃ j, C.X j ⊨ p ∧ ∀ i, C.idx (v i) ≠ j := by
  simp only [outside,Formula.realize_iExs,Formula.realize_inf,Formula.realize_relabel,
    Formula.realize_iInf,Formula.realize_not,Formula.realize_rel₂,Term.realize_var,
    Sum.elim_inl,Sum.elim_inr,here_iff C,Function.comp_apply]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨_,hx,fun i he => h i ((C.eqv _ _).mpr he)⟩
  · rintro ⟨j,hj,h⟩
    refine ⟨fun _ => C.rep j,?_,fun i hi => h i ?_⟩
    · exact Eq.mpr (congrArg (fun i => C.X i ⊨ p) (C.idx_rep j)) hj
    · simpa using (C.eqv _ _).mp hi

variable {C K} {A : L.Theory}

theorem Dense.transfer [Nonempty B] [Nonempty D] (h : Dense A C) (e : B ≅[Plus L] D)
    (K : Chart L D) : Dense A K := by
  classical
  constructor
  · intro j
    refine ⟨fun p hp => ?_⟩
    have hu := universal e (here p) (by
      intro v
      rw [here_iff C]
      have := h.models (C.idx (v ()))
      exact A.realize_sentence_of_mem hp) (fun _ => K.rep j)
    rwa [here_iff K,K.idx_rep] at hu
  · intro p hp s
    have hu := universal e (outside (↥s) p) (by
      intro v
      rw [outside_iff C]
      obtain ⟨i,hi,hi'⟩ := h.fresh p hp (Finset.univ.image (C.idx ∘ v))
      exact ⟨i,hi',fun k he => hi (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,he⟩)⟩)
      (fun a => K.rep a.val)
    obtain ⟨j,hj,hout⟩ := (outside_iff K _ _).mp hu
    exact ⟨j,fun hj' => hout ⟨j,hj'⟩ (K.idx_rep j),hj⟩

theorem chart_of_equiv [Nonempty B] [Nonempty D] (h : Dense A C)
    (e : B ≅[Plus L] D) : ∃ K : Chart L D, Dense A K := by
  let K := split (C.partitioned.transfer e)
  exact ⟨K,h.transfer e K⟩

theorem class_map (C : Chart L B) (K : Chart L D) (f : B ↪ₑ[Plus L] D) (i : C.I) :
    ∃ j : K.I, Nonempty (C.X i ↪ₑ[L] K.X j) := by
  let j := K.idx (f (C.rep i))
  have he (x : C.X i) : K.idx (f (C.inc i x)) = j := by
    apply (K.eqv _ _).mp
    have hp := (f.map_rel (E L) ![C.inc i x,C.rep i]).mpr
      ((C.eqv _ _).mpr ((C.index _ _).trans (C.idx_rep _).symm))
    have ea : f ∘ ![C.inc i x,C.rep i] = ![f (C.inc i x),f (C.rep i)] := by
      ext k
      fin_cases k <;> rfl
    rw [ea] at hp
    exact hp
  choose g hg using fun x => K.onto j _ (he x)
  refine ⟨j,⟨⟨g,?_⟩⟩⟩
  intro n p x
  rw [← restrict_formula K (r := f (C.rep i)) (show K.idx (f (C.rep i)) = j from rfl),
    ← restrict_formula C (C.idx_rep i)]
  have ea : arg (f (C.rep i)) (K.inc j ∘ (g ∘ x)) = f ∘ arg (C.rep i) (C.inc i ∘ x) := by
    funext k
    cases k with
    | none => rfl
    | some k => exact hg _
  rw [ea]
  exact f.map_formula _ _

end LeastSpectrum.Sums

end

/-!
## The finite comparison step for sums

For each occupied pair of classes we keep local tuples agreeing on a
finite set P of formulas. Positions outside a class are filled arbitrarily.
For one move we must anticipate both a new local point and a dummy
coordinate in all unaffected classes. At a fresh class we ask for the
existential closure of one finite conjunction of signed formulas.
-/
noncomputable section
namespace LeastSpectrum.Sums
open FirstOrder FirstOrder.Language
universe u
variable {L : Language.{u,u}} {α β : Type} {B D : Type u}

def add (x : α → B) (b : B) : α ⊕ Unit → B := Sum.elim x (fun _ => b)

def Agree [L.Structure B] [L.Structure D] (P : Finset (L.Formula α))
    (x : α → B) (y : α → D) : Prop := ∀ p ∈ P, p.Realize x ↔ p.Realize y

def describe (P : Finset (L.Formula α)) (s : Set P) : L.Formula α := by
  classical
  exact Formula.iInf (fun p : P => if p ∈ s then p.val else p.val.not)

def profile [L.Structure B] (P : Finset (L.Formula α)) (x : α → B) : Set P :=
  {p | p.val.Realize x}

theorem describe_iff [L.Structure B] [L.Structure D] (P : Finset (L.Formula α))
    (x : α → B) (y : α → D) :
    (describe P (profile P x)).Realize y ↔ Agree P x y := by
  classical
  rw [describe,Formula.realize_iInf]
  constructor
  · intro h p hp
    specialize h ⟨p,hp⟩
    simp only [profile,Set.mem_ofPred] at h
    split at h
    · exact iff_of_true (by assumption) h
    · exact iff_of_false (by assumption) (Formula.realize_not.mp h)
  · intro h p
    have e := h p.val p.property
    simp only [profile,Set.mem_ofPred]
    split
    · exact e.mp (by assumption)
    · exact Formula.realize_not.mpr (fun a => by apply ‹¬p.val.Realize x›; exact e.mpr a)

def previous [Finite α] (P : Finset (L.Formula (α ⊕ Unit))) : Finset (L.Formula α) := by
  classical
  let _ := Fintype.ofFinite α
  exact (Finset.univ.image (fun s : Set P => Formula.iExs Unit (describe P s))) ∪
    (Finset.univ.biUnion (fun i : α => P.image (Formula.relabel (Sum.elim id fun _ => i))))

theorem Agree.move [L.Structure B] [L.Structure D] [Finite α]
    {P : Finset (L.Formula (α ⊕ Unit))} {x : α → B} {y : α → D}
    (h : Agree (previous P) x y) (a : B) : ∃ b, Agree P (add x a) (add y b) := by
  classical
  let s := profile P (add x a)
  have he := h (Formula.iExs Unit (describe P s)) (by
    unfold previous
    exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩)))
  have ha : (describe P s).Realize (add x a) :=
    (describe_iff _ _ _).mpr (fun _ _ => Iff.rfl)
  obtain ⟨v,hv⟩ := Formula.realize_iExs.mp (he.mp (Formula.realize_iExs.mpr ⟨fun _ => a,ha⟩))
  refine ⟨v (), (describe_iff _ _ _).mp ?_⟩
  have : (fun _ : Unit => v ()) = v := by funext i; cases i; rfl
  unfold add
  rw [this]
  exact hv

theorem Agree.repeat [L.Structure B] [L.Structure D] [Finite α]
    {P : Finset (L.Formula (α ⊕ Unit))} {x : α → B} {y : α → D}
    (h : Agree (previous P) x y) (i : α) : Agree P (add x (x i)) (add y (y i)) := by
  classical
  intro p hp
  let _ := Fintype.ofFinite α
  have e := h (p.relabel (Sum.elim id fun _ => i)) (by
    unfold previous
    exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩)))
  rw [Formula.realize_relabel,Formula.realize_relabel,Sum.comp_elim,Sum.comp_elim] at e
  exact e

variable [(Plus L).Structure B] [(Plus L).Structure D] {C : Chart L B} {K : Chart L D}
    {x : α → B} {y : α → D} {A : L.Theory}

def Fits (C : Chart L B) (x : α → B) (i : C.I) (a : α → C.X i) :=
  ∀ k, C.idx (x k) = i → C.inc i (a k) = x k

def Cell (P : Finset (L.Formula α)) (C : Chart L B) (x : α → B) (i : C.I)
    (K : Chart L D) (y : α → D) (j : K.I) :=
  ∃ (a : α → C.X i) (b : α → K.X j), Fits C x i a ∧ Fits K y j b ∧ Agree P a b

structure Match (P : Finset (L.Formula α)) (C : Chart L B) (x : α → B)
    (K : Chart L D) (y : α → D) : Prop where
  eq : ∀ a b, C.idx (x a) = C.idx (x b) ↔ K.idx (y a) = K.idx (y b)
  cell : ∀ k, Cell P C x (C.idx (x k)) K y (K.idx (y k))

namespace Match
theorem symm {P : Finset (L.Formula α)} (h : Match P C x K y) : Match P K y C x where
  eq a b := (h.eq a b).symm
  cell k := by
    obtain ⟨a,b,ha,hb,e⟩ := h.cell k
    exact ⟨b,a,hb,ha,fun p hp => (e p hp).symm⟩

theorem mono {P Q : Finset (L.Formula α)} (h : Match P C x K y) (e : Q ⊆ P) :
    Match Q C x K y where
  eq := h.eq
  cell k := by
    obtain ⟨a,b,ha,hb,d⟩ := h.cell k
    exact ⟨a,b,ha,hb,fun p hp => d p (e hp)⟩

variable [Finite α] {P : Finset (L.Formula (α ⊕ Unit))}

/-- Match the class of the new element, either already occupied or fresh. -/
theorem move_class (hc : Dense A C) (hk : Dense A K) (h : Match (previous P) C x K y)
    (i : C.I) (z : C.X i) :
    ∃ (j : K.I) (w : K.X j),
      (∀ k, C.idx (x k) = i ↔ K.idx (y k) = j) ∧
      Cell P C (add x (C.inc i z)) i K (add y (K.inc j w)) j := by
  classical
  by_cases used : ∃ k, C.idx (x k) = i
  · obtain ⟨k,rfl⟩ := used
    obtain ⟨a,b,ha,hb,d⟩ := h.cell k
    obtain ⟨w,hw⟩ := d.move z
    refine ⟨_,w,fun l => h.eq l k,add a z,add b w,?_,?_,hw⟩
    · rintro (l|l) hl
      · exact ha l hl
      · rfl
    · rintro (l|l) hl
      · exact hb l hl
      · rfl
  · let a : α ⊕ Unit → C.X i := fun _ => z
    let p := describe P (profile P a)
    have : C.X i ⊨ A := hc.models i
    have hp : Possible A p.exClosure :=
      ⟨Theory.ModelType.of A (C.X i),(close_iff p).mpr
        ⟨a,(describe_iff _ _ _).mpr (fun _ _ => Iff.rfl)⟩⟩
    let _ := Fintype.ofFinite α
    obtain ⟨j,hj,hp'⟩ := hk.fresh _ hp (Finset.univ.image (K.idx ∘ y))
    obtain ⟨b,hb⟩ := (close_iff p).mp hp'
    have fresh (k : α) : K.idx (y k) ≠ j := fun e =>
      hj (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,e⟩)
    refine ⟨j,b (.inr ()),fun k => iff_of_false (fun he => used ⟨k,he⟩) (fresh k),
      a,b,?_,?_,(describe_iff _ _ _).mp hb⟩
    · rintro (l|l) hl
      · exact (used ⟨l,hl⟩).elim
      · rfl
    · rintro (l|l) hl
      · exact (fresh l hl).elim
      · cases l; rfl

theorem move (hc : Dense A C) (hk : Dense A K) (h : Match (previous P) C x K y)
    (v : B) : ∃ w, Match P C (add x v) K (add y w) := by
  obtain ⟨i,z,rfl⟩ : ∃ i, ∃ z, C.inc i z = v := ⟨C.idx v, C.onto _ _ rfl⟩
  obtain ⟨j,w,paired,cell⟩ := h.move_class hc hk i z
  refine ⟨K.inc j w,?_,?_⟩
  · rintro (a|a) (b|b)
    · exact h.eq a b
    · simpa only [add,Sum.elim_inl,Sum.elim_inr,C.index,K.index] using paired a
    · simp only [add,Sum.elim_inl,Sum.elim_inr,C.index,K.index]
      exact (eq_comm.trans (paired b)).trans eq_comm
    · exact iff_of_true rfl rfl
  · rintro (k|k)
    · change Cell P C _ (C.idx (x k)) K _ (K.idx (y k))
      by_cases e : C.idx (x k) = i
      · rw [e,(paired k).mp e]
        exact cell
      · obtain ⟨a,b,ha,hb,d⟩ := h.cell k
        refine ⟨add a (a k),add b (b k),?_,?_,d.repeat k⟩
        · rintro (l|l) hl
          · exact ha l hl
          · exact (e (hl.symm.trans (C.index i z))).elim
        · rintro (l|l) hl
          · exact hb l hl
          · exact (e ((paired k).mpr (hl.symm.trans (K.index j w)))).elim
    · simp only [add,Sum.elim_inr,C.index,K.index]
      exact cell
end Match
end LeastSpectrum.Sums

end

/-!
## Elementary equivalence and elementary maps of dense sums

Induction on a Mathlib formula supplies a finite set of local tests
sufficient to decide it, uniformly over the two tuples. This proves
elementary equivalence at the empty tuple and elementarity of maps
assembled from disjoint class maps.
-/
noncomputable section
namespace LeastSpectrum.Sums
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u
variable {L : Language.{u,u}} {α β : Type} {B D : Type u} {n : ℕ}
    [(Plus L).Structure B] [(Plus L).Structure D] {C : Chart L B} {K : Chart L D}
    {x : α → B} {y : α → D} {A : L.Theory}

namespace Match
theorem equality {P : Finset (L.Formula α)} (h : Match P C x K y)
    (k l : α) (he : (var k).equal (var l) ∈ P) : x k = x l ↔ y k = y l := by
  by_cases e : C.idx (x l) = C.idx (x k)
  · obtain ⟨a,b,ha,hb,hp⟩ := h.cell k
    have d := hp _ he
    simp only [Formula.realize_equal,Term.realize_var] at d
    calc
      x k = x l ↔ C.inc _ (a k) = C.inc _ (a l) := by rw [ha k rfl,ha l e]
      _ ↔ K.inc _ (b k) = K.inc _ (b l) := by rw [(C.inj _).eq_iff,(K.inj _).eq_iff,d]
      _ ↔ y k = y l := by rw [hb k rfl,hb l ((h.eq _ _).mp e)]
  · exact iff_of_false (fun he' => e (congrArg _ he'.symm))
      (fun he' => e ((h.eq l k).mpr (congrArg _ he'.symm)))

theorem relation {P : Finset (L.Formula α)} (h : Match P C x K y)
    (R : L.Relations n) (k : Fin n → α) (i : Fin n)
    (hr : R.formula (var ∘ k) ∈ P) :
    RelMap (loc R) (x ∘ k) → RelMap (loc R) (y ∘ k) := by
  intro e
  obtain ⟨a,b,ha,hb,hp⟩ := h.cell (k i)
  have he (j) : C.idx (x (k j)) = C.idx (x (k i)) := C.together R _ e j i
  have ea : C.inc _ ∘ (a ∘ k) = x ∘ k := funext fun j => ha _ (he j)
  have eb : K.inc _ ∘ (b ∘ k) = y ∘ k := funext fun j => hb _ ((h.eq _ _).mp (he j))
  have p := hp _ hr
  simp only [Formula.realize_rel,Function.comp_apply,Term.realize_var] at p
  rw [← ea, C.internal] at e
  rw [← eb,K.internal]
  exact p.mp e
end Match

def eval (p : (Plus L).BoundedFormula α n) (e : α ⊕ Fin n → β) (x : β → B) :=
  p.Realize (x ∘ e ∘ Sum.inl) (x ∘ e ∘ Sum.inr)

def more (e : α ⊕ Fin n → β) : α ⊕ Fin (n+1) → β ⊕ Unit :=
  Sum.elim (Sum.inl ∘ e ∘ Sum.inl)
    (Fin.snoc (fun j => Sum.inl (e (.inr j))) (.inr ()))

theorem eval_all (p : (Plus L).BoundedFormula α (n+1)) (e : α ⊕ Fin n → β)
    (x : β → B) : eval p.all e x ↔ ∀ b : B, eval p (more e) (add x b) := by
  simp only [eval,BoundedFormula.Realize,more,Sum.elim_comp_inl,
    Sum.elim_comp_inr,Fin.comp_snoc]
  rfl

theorem assignment (e : α ⊕ Fin n → β) (x : β → B) :
    Sum.elim (x ∘ e ∘ Sum.inl) (x ∘ e ∘ Sum.inr) = x ∘ e := by
  funext k
  cases k <;> rfl

variable [L.IsRelational]
theorem finite_tests (hp : Positive L) (hc : Dense A C) (hk : Dense A K)
    (p : (Plus L).BoundedFormula α n) {β : Type} [Finite β] (e : α ⊕ Fin n → β) :
    ∃ P : Finset (L.Formula β), ∀ (x : β → B) (y : β → D), Match P C x K y →
      (eval p e x ↔ eval p e y) := by
  classical
  induction p generalizing β with
  | falsum => exact ⟨∅,fun _ _ _ => Iff.rfl⟩
  | equal a b =>
    refine ⟨{(var (e (name a))).equal (var (e (name b)))},fun x y h => ?_⟩
    simp only [eval,BoundedFormula.Realize,name_eval,assignment,Function.comp_apply]
    exact h.equality _ _ (Finset.mem_singleton_self _)
  | @rel n l R ts =>
    let k := fun i => e (name (ts i))
    cases R with
    | inl R =>
      refine ⟨{R.formula (var ∘ k)},fun x y h => ?_⟩
      simp only [eval,BoundedFormula.Realize,name_eval,assignment,Function.comp_apply]
      exact ⟨h.relation R k ⟨0,hp R⟩ (Finset.mem_singleton_self _),
        h.symm.relation R k ⟨0,hp R⟩ (Finset.mem_singleton_self _)⟩
    | inr R =>
      cases R
      refine ⟨∅,fun x y h => ?_⟩
      simp only [eval,BoundedFormula.Realize,name_eval,assignment,Function.comp_apply]
      exact (C.same_iff (x ∘ k)).trans ((h.eq _ _).trans (K.same_iff (y ∘ k)).symm)
  | imp p q ip iq =>
    obtain ⟨P,hP⟩ := ip e
    obtain ⟨Q,hQ⟩ := iq e
    refine ⟨P ∪ Q,fun x y h => ?_⟩
    exact imp_congr (hP x y (h.mono Finset.subset_union_left))
      (hQ x y (h.mono Finset.subset_union_right))
  | all p ih =>
    let _ := Fintype.ofFinite β
    obtain ⟨P,hP⟩ := ih (more e)
    refine ⟨previous P,fun x y h => ?_⟩
    rw [eval_all,eval_all]
    constructor
    · intro t b
      obtain ⟨a,ha⟩ := h.symm.move hk hc b
      exact (hP _ _ ha.symm).mp (t a)
    · intro t a
      obtain ⟨b,hb⟩ := h.move hc hk a
      exact (hP _ _ hb).mpr (t b)

theorem decide_formula (hp : Positive L) (hc : Dense A C) (hk : Dense A K)
    [Finite α] (p : (Plus L).Formula α)
    (h : ∀ P, Match P C x K y) : p.Realize x ↔ p.Realize y := by
  let e : α ⊕ Fin 0 → α := Sum.elim id Fin.elim0
  obtain ⟨P,hP⟩ := finite_tests hp hc hk p e
  have t := hP x y (h P)
  unfold eval at t
  rw [Subsingleton.elim (x ∘ e ∘ Sum.inr) default,Subsingleton.elim (y ∘ e ∘ Sum.inr) default] at t
  exact t

theorem dense_equiv (hp : Positive L) (hc : Dense A C) (hk : Dense A K) :
    B ≅[Plus L] D := by
  apply elementarilyEquivalent_iff.mpr
  intro p
  exact decide_formula hp hc hk p (x := default) (y := default)
    (fun P => ⟨fun k => k.elim,fun k => k.elim⟩)

/-- Send distinct classes to distinct classes, independently. -/
theorem assemble (hp : Positive L) (hc : Dense A C) (hk : Dense A K)
    (ρ : C.I → K.I) (hin : Function.Injective ρ)
    (F : ∀ i, C.X i ↪ₑ[L] K.X (ρ i)) : Nonempty (B ↪ₑ[Plus L] D) := by
  let f : B → D := fun b => K.inc (ρ (C.idx b)) (F (C.idx b) (C.proj (C.idx b) b))
  have e (b) : K.idx (f b) = ρ (C.idx b) := K.index _ _
  have comm (i) (a : C.X i) : f (C.inc i a) = K.inc (ρ i) (F i a) := by
    unfold f
    rw [C.index, C.proj_inc]
  refine ⟨⟨f,?_⟩⟩
  intro n p x
  symm
  apply decide_formula hp hc hk
  intro P
  constructor
  · intro a b
    rw [Function.comp_apply,Function.comp_apply,e,e,hin.eq_iff]
  · intro k
    rw [Function.comp_apply,e]
    let i := C.idx (x k)
    let a := C.proj i ∘ x
    refine ⟨a,F i ∘ a,fun l hl => C.inc_proj hl,?_,fun q _ => ((F i).map_formula q a).symm⟩
    intro l hl
    have hl' : C.idx (x l) = i := hin ((e (x l)).symm.trans hl)
    exact (comm i (a l)).symm.trans (congrArg f (C.inc_proj hl'))

end LeastSpectrum.Sums

end

/-!
## Cardinal estimates, standard domains and simultaneous elementary embeddings

All support and model sizes are measured in the same universe as the
language. The joint embedding proof works for arbitrary infinite language
sizes bounded by the requested cardinal.
-/
noncomputable section
namespace LeastSpectrum.Sums
open FirstOrder FirstOrder.Language Cardinal
universe u

variable {L : Language.{u,u}} {T A : L.Theory} {κ μ : Cardinal.{u}} {I : Type u}

theorem sigma_bound (hk : ℵ₀ ≤ κ) (hi : #I ≤ κ) {X : I → Type u}
    (hx : ∀ i, #(X i) ≤ κ) : #(Σ i, X i) ≤ κ := by
  rw [mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ => κ) hx).trans ?_
  rw [sum_const,lift_id,lift_id]
  exact mul_le_of_le hk hi le_rfl

/-- Structures on the fixed domain κ.out, including proof of modelhood. -/
structure On (T : L.Theory) (κ : Cardinal.{u}) where
  str : L.Structure κ.out
  model : @Theory.Model L κ.out str T
  ne : Nonempty κ.out

def On.obj (x : On T κ) : Theory.ModelType.{u,u,u} T :=
  @Theory.ModelType.of L T κ.out x.str x.model x.ne

theorem On.size (x : On T κ) : #x.obj = κ := mk_out κ

theorem on_domain (M : Theory.ModelType.{u,u,u} T) (h : #M = κ) :
    ∃ x : On T κ, Nonempty (M ↪ₑ[L] x.obj) := by
  obtain ⟨e⟩ := Cardinal.eq.mp (h.trans (mk_out κ).symm)
  let N := Theory.ModelType.equivInduced (M := M) e
  let _ : L.Structure κ.out := e.inducedStructure
  exact ⟨⟨N.struc,N.is_model,N.nonempty'⟩,⟨e.inducedStructureEquiv.toElementaryEmbedding⟩⟩

theorem cover_exists (T : L.Theory) (hk : ℵ₀ ≤ κ) (hl : L.card ≤ κ) (hm : κ ≤ μ) :
    (sizes T κ μ elem).Nonempty := by
  have ext (x : On T κ) : ∃ J : Theory.ModelType.{u,u,u} T, #J = μ ∧ elem x.obj J := by
    have : Infinite x.obj := infinite_iff.mpr (by rw [x.size]; exact hk)
    obtain ⟨N,⟨e⟩,he⟩ := exists_elementaryEmbedding_card_eq_of_ge L x.obj μ
      (lift_le.mpr (hl.trans hm)) (lift_le.mpr (x.size.le.trans hm))
    have : Nonempty N := e.elementarilyEquivalent.nonempty
    exact ⟨(e.elementarilyEquivalent.theory_model (T := T)).bundled,he,⟨e⟩⟩
  choose F hF h using ext
  refine ⟨#(On T κ),On T κ,rfl,F,hF,?_⟩
  intro M hm'
  obtain ⟨x,⟨e⟩⟩ := on_domain M hm'
  exact ⟨x,⟨(h x).some.comp e⟩⟩

theorem singleton_cover (hk : ℵ₀ ≤ κ) (hl : L.card ≤ κ) (hm : κ ≤ μ)
    (hb : ∃ M : Theory.ModelType.{u,u,u} T, #M = κ) :
    univ T κ μ = 1 ↔ ∃ J : Theory.ModelType.{u,u,u} T, #J = μ ∧
      ∀ B : Theory.ModelType.{u,u,u} T, #B = κ → elem B J := by
  have attain : univ T κ μ ∈ sizes T κ μ elem := csInf_mem (cover_exists _ hk hl hm)
  obtain ⟨I,hI,F,hF,hcov⟩ := attain
  constructor
  · intro h
    obtain ⟨e⟩ := Cardinal.eq.mp ((hI.trans h).trans (mk_punit.{u}).symm)
    refine ⟨F (e.symm PUnit.unit),hF _,fun B hB => ?_⟩
    obtain ⟨i,hi⟩ := hcov B hB
    rwa [show e.symm PUnit.unit = i from e.injective (Subsingleton.elim _ _)]
  · rintro ⟨J,hJ,h⟩
    refine le_antisymm (csInf_le' ?_) ?_
    · exact ⟨PUnit,mk_punit,fun _ => J,fun _ => hJ,fun B hB => ⟨PUnit.unit,h B hB⟩⟩
    · obtain ⟨B,hB⟩ := hb
      obtain ⟨i,_⟩ := hcov B hB
      have : Nonempty I := ⟨i⟩
      rw [← hI]
      exact Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero I)

/-- A family of at most κ models, each of size at most κ, has one
elementary joint target on κ. This includes the empty family. -/
theorem joint (ht : T.IsComplete) (hin : L.infiniteTheory ⊆ T)
    (hk : ℵ₀ ≤ κ) (hl : L.card ≤ κ)
    (X : I → Type u) [∀ i, L.Structure (X i)] [∀ i, Nonempty (X i)]
    (hm : ∀ i, X i ⊨ T) (hi : #I ≤ κ) (hx : ∀ i, #(X i) ≤ κ) :
    ∃ N : On T κ, ∀ i, Nonempty (X i ↪ₑ[L] N.obj) := by
  classical
  obtain ⟨M⟩ := ht.1
  have : Infinite M := L.model_infiniteTheory_iff.mp (M.is_model.mono hin)
  let J := fun i => {a : Fact L (X i) // a.form.Realize id}
  let p : (Σ i, J i) → L.Formula (Σ i, X i) :=
    fun a => a.2.val.form.relabel (Sigma.mk a.1)
  have finite (s : Finset (Σ i, J i)) :
      ∃ x : (Σ i, X i) → M, ∀ a ∈ s, (p a).Realize x := by
    have each (i : I) : ∃ y : X i → M, ∀ a : J i, Sigma.mk i a ∈ s → a.val.form.Realize y := by
      let t := s.preimage (Sigma.mk i) (@sigma_mk_injective I J i).injOn
      let q := Formula.iInf (fun a : t => a.val.val.form)
      have := hm i
      obtain ⟨y,hy⟩ := transfer (equiv_of_complete ht (X i) M) q
        ⟨id,Formula.realize_iInf.mpr fun a => a.val.property⟩
      exact ⟨y,fun a ha => Formula.realize_iInf.mp hy ⟨a,Finset.mem_preimage.mpr ha⟩⟩
    choose y hy using each
    refine ⟨fun z => y z.1 z.2,?_⟩
    rintro ⟨i,a⟩ ha
    exact Formula.realize_relabel.mpr (hy i a ha)
  obtain ⟨B,hB,x,h⟩ := realize_family (T := T) M κ hk (lift_le.mpr hl)
    (sigma_bound hk hi hx) p finite
  obtain ⟨N,⟨e⟩⟩ := on_domain B hB
  refine ⟨N,fun i => ?_⟩
  have hb : Nonempty (X i ↪ₑ[L] B) := by
    apply elementary_of_truth (x ∘ Sigma.mk i)
    intro n q y hy
    let a : J i := ⟨⟨n,q,y⟩,Formula.realize_relabel.mpr hy⟩
    have hh := h ⟨i,a⟩
    change ((q.relabel y).relabel (Sigma.mk i)).Realize x at hh
    rw [Formula.realize_relabel,Formula.realize_relabel] at hh
    exact hh
  exact ⟨e.comp hb.some⟩
end LeastSpectrum.Sums

end

/-!
## Partially supported products of complete extensions

The points of the index space are maximal satisfiable theories containing
A. A coordinate is an actual model on the fixed standard domain, not an
isomorphism type or just a theory. The relation below is equation (6).
-/
noncomputable section
namespace LeastSpectrum.Sums
open FirstOrder FirstOrder.Language Cardinal
universe u

variable {L : Language.{u,u}} {A : L.Theory} {κ μ : Cardinal.{u}}

structure Setup (A : L.Theory) : Prop where
  positive : Positive L
  large : ℵ₀ ≤ L.card
  sat : A.IsSatisfiable
  inf : L.infiniteTheory ⊆ A

abbrev Point (A : L.Theory) := {T : L.Theory // A ⊆ T ∧ T.IsMaximal}

structure Profile (A : L.Theory) (κ : Cardinal.{u}) where
  support : Set (Point A)
  small : #support ≤ κ
  val : ∀ t : support, On t.val.val κ

namespace Profile

def blank (A : L.Theory) (κ : Cardinal.{u}) : Profile A κ where
  support := ∅
  small := by simp
  val t := False.elim t.property

abbrev coord (p : Profile A κ) (t : p.support) := (p.val t).obj

def Below (p : Profile A κ) (q : Profile A μ) :=
  ∀ t : p.support, ∃ s : q.support, t.val = s.val ∧ Nonempty (p.coord t ↪ₑ[L] q.coord s)

theorem support_le {p : Profile A κ} {q : Profile A μ} (h : Below p q) :
    p.support ⊆ q.support := by
  intro t ht
  obtain ⟨s,e,_⟩ := h ⟨t,ht⟩
  exact Eq.mp (congrArg (fun z => z ∈ q.support) e.symm) s.property

theorem point_eq {t s : Point A} (M : Theory.ModelType.{u,u,u} t.val)
    (N : Theory.ModelType.{u,u,u} s.val) (e : M ↪ₑ[L] N) : t = s := by
  apply Subtype.ext
  ext p
  rw [t.property.2.mem_iff_models,s.property.2.mem_iff_models,
    ← t.property.2.isComplete.realize_sentence_iff p M,
    ← s.property.2.isComplete.realize_sentence_iff p N]
  exact e.map_sentence p

theorem of_maps {p : Profile A κ} {q : Profile A μ}
    (h : ∀ t : p.support, ∃ s : q.support, Nonempty (p.coord t ↪ₑ[L] q.coord s)) :
    Below p q := by
  intro t
  obtain ⟨s,⟨e⟩⟩ := h t
  exact ⟨s,point_eq (t := t.val) (s := s.val) _ _ e,⟨e⟩⟩

end Profile

/-- A summary replaces all occurrences of each theory by one joint target. -/
theorem summarize (a : Setup A) (hl : L.card ≤ κ) {B : Type u} [(Plus L).Structure B]
    {C : Chart L B} (h : Dense A C) (hb : #B = κ) :
    ∃ p : Profile A κ, ∀ i, ∃ t : p.support, Nonempty (C.X i ↪ₑ[L] p.coord t) := by
  let theoryAt : C.I → Point A := fun i =>
    ⟨L.completeTheory (C.X i), Theory.model_iff_subset_completeTheory.mp (h.models i),
      completeTheory.isMaximal _ _⟩
  let S := Set.range theoryAt
  have ci : #C.I ≤ κ := C.size_index.trans hb.le
  have coord (t : S) : ∃ J : On t.val.val κ,
      ∀ i, theoryAt i = t.val → Nonempty (C.X i ↪ₑ[L] J.obj) := by
    let I := {i : C.I // theoryAt i = t.val}
    have mi (i : I) : C.X i.val ⊨ t.val.val := by
      have e : L.completeTheory (C.X i.val) = t.val.val := congrArg Subtype.val i.property
      rw [← e]
      exact model_completeTheory
    obtain ⟨J,hJ⟩ := joint t.val.property.2.isComplete
      (a.inf.trans t.val.property.1) (a.large.trans hl) hl (fun i : I => C.X i.val) mi
      ((mk_subtype_le _).trans ci) (fun i => (C.size_class _).trans hb.le)
    exact ⟨J,fun i he => hJ ⟨i,he⟩⟩
  choose F hF using coord
  exact ⟨⟨S,mk_range_le.trans ci,F⟩,fun i => ⟨⟨theoryAt i,i,rfl⟩,hF _ i rfl⟩⟩

/-- One background summand for every sentence consistent with A. -/
abbrev Seed (A : L.Theory) := {p : L.Sentence // Possible A p}

theorem Setup.seed_small (a : Setup A) : #(Seed A) ≤ L.card := by
  have h : #L.Sentence ≤ #(Σ n, L.BoundedFormula Empty n) :=
    mk_le_of_injective (f := fun p : L.Sentence => (⟨0,p⟩ : Σ n, L.BoundedFormula Empty n))
      (@sigma_mk_injective ℕ (fun n => L.BoundedFormula Empty n) 0)
  refine (mk_subtype_le _).trans (h.trans (BoundedFormula.card_le.trans ?_))
  rw [mk_empty,lift_zero,zero_add,lift_uzero]
  exact max_le a.large le_rfl

theorem Setup.seed_nonempty (a : Setup A) : Nonempty (Seed A) :=
  ⟨⟨⊤,a.sat.some,by simp [Sentence.Realize]⟩⟩

theorem Setup.seed_exists (a : Setup A) (p : Seed A) :
    ∃ N : Theory.ModelType.{u,u,u} A, #N = L.card ∧ N ⊨ p.val := by
  obtain ⟨M,hM⟩ := p.property
  have : Infinite M := L.model_infiniteTheory_iff.mp (M.is_model.mono a.inf)
  obtain ⟨N,e,hn⟩ := exists_elementarilyEquivalent_card_eq L M L.card a.large le_rfl
  exact ⟨e.toModel A,hn,(e.realize_sentence p.val).mp hM⟩

def Setup.base (a : Setup A) : Family A (Seed A) := fun p => (a.seed_exists p).choose

theorem Setup.base_size (a : Setup A) (p : Seed A) : #(a.base p) = L.card :=
  (a.seed_exists p).choose_spec.1
theorem Setup.base_sat (a : Setup A) (p : Seed A) : a.base p ⊨ p.val :=
  (a.seed_exists p).choose_spec.2

variable (a : Setup A) (p : Profile A κ)

/-- Include κ copies of each coordinate and of each background summand. -/
abbrev Index (p : Profile A κ) := (Seed A ⊕ p.support) × κ.out

def blocks (a : Setup A) (p : Profile A κ) : Family A (Index p)
  | (.inl t,_) => a.base t
  | (.inr t,_) => (p.coord t).subtheoryModel t.val.property.1

theorem blocks_size (hl : L.card ≤ κ) (i : Index p) : #(blocks a p i) ≤ κ := by
  rcases i with ⟨t|t,r⟩
  · exact (a.base_size t).le.trans hl
  · exact (p.val t).size.le

theorem total_size (hl : L.card ≤ κ) : #(Total (blocks a p)) = κ := by
  have hk := a.large.trans hl
  have hi : #(Index p) ≤ κ := by
    rw [Index,mk_prod,lift_id,lift_id,mk_out,mk_sum,lift_id,lift_id]
    exact mul_le_of_le hk (add_le_of_le hk (a.seed_small.trans hl) p.small) le_rfl
  refine le_antisymm (sigma_bound hk hi (blocks_size a p hl)) ?_
  let t := Classical.choice a.seed_nonempty
  let f : κ.out → Total (blocks a p) := fun r =>
    ⟨(.inl t,r),Classical.choice (a.base t).nonempty'⟩
  have hf : Function.Injective f := fun _ _ e => congrArg (fun z : Total (blocks a p) => z.1.2) e
  exact (mk_out κ).symm.le.trans (mk_le_of_injective hf)

variable [L.IsRelational]
abbrev Space (a : Setup A) (p : Profile A κ) := Total (blocks a p)
instance spaceStructure : (Plus L).Structure (Space a p) := sumStructure (blocks a p)
def chart (a : Setup A) (p : Profile A κ) : Chart L (Space a p) :=
  sumChart (blocks a p) a.positive

theorem rich (hl : L.card ≤ κ) : Dense A (chart a p) := by
  classical
  have : Infinite κ.out := infinite_iff.mpr (by rw [mk_out]; exact a.large.trans hl)
  constructor
  · exact fun i => (blocks a p i).is_model
  · intro φ hφ s
    let t : Seed A := ⟨φ,hφ⟩
    obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset
      (s.image (fun i : (chart a p).I => (show Index p from i).2))
    let i : Index p := (.inl t,r)
    exact ⟨i,fun he => hr (Finset.mem_image.mpr ⟨i,he,rfl⟩),a.base_sat t⟩

/-- The complete theory of the disjoint sum with only background classes. -/
abbrev baseSpace (a : Setup A) := Space a (Profile.blank A L.card)
def sumTheory (a : Setup A) := (Plus L).completeTheory (baseSpace a)

omit [L.IsRelational] in
theorem space_infinite (hl : L.card ≤ κ) : Infinite (Space a p) :=
  infinite_iff.mpr ((a.large.trans hl).trans (total_size a p hl).symm.le)

theorem space_model (hl : L.card ≤ κ) : Space a p ⊨ sumTheory a := by
  have e := dense_equiv a.positive (rich a (Profile.blank A L.card) le_rfl) (rich a p hl)
  exact e.theory_model_iff.mp (show baseSpace a ⊨ sumTheory a from model_completeTheory)

def bundle (hl : L.card ≤ κ) : Theory.ModelType.{u,u,u} (sumTheory a) :=
  @Theory.ModelType.of _ _ (Space a p) _ (space_model a p hl) (space_infinite a p hl).nonempty

theorem sum_complete : (sumTheory a).IsComplete := by
  have : Infinite (baseSpace a) := space_infinite a _ le_rfl
  exact completeTheory.isComplete _ _

theorem has_chart (M : Theory.ModelType.{u,u,u} (sumTheory a)) :
    ∃ C : Chart L M, Dense A C := by
  have : Infinite (baseSpace a) := space_infinite a _ le_rfl
  have : baseSpace a ⊨ sumTheory a := model_completeTheory
  exact chart_of_equiv (rich a (Profile.blank A L.card) le_rfl)
    (equiv_of_complete (sum_complete a) (baseSpace a) M)
end LeastSpectrum.Sums

end

/-!
## Theorem 4. A product formula for universality numbers

The two reductions use exactly the same family index type. For the
minimum in (7) we then take the range, removing any repetitions. The
single-host case gives (8), including the cardinality condition on
the space of completions.
-/
noncomputable section
namespace LeastSpectrum.Sums
open FirstOrder FirstOrder.Language Cardinal
universe u

variable {L : Language.{u,u}} {A : L.Theory} {κ μ : Cardinal.{u}}

def ProductSizes (A : L.Theory) (κ μ : Cardinal.{u}) : Set Cardinal.{u} :=
  {χ | ∃ Q : Set (Profile A μ), #Q = χ ∧ ∀ p : Profile A κ, ∃ q ∈ Q, p.Below q}

variable [L.IsRelational] (a : Setup A) (hl : L.card ≤ κ) (hm : κ ≤ μ)

include a hl in
theorem lower_map (H : Theory.ModelType.{u,u,u} (sumTheory a)) (hH : #H = μ) (hμ : L.card ≤ μ) :
    ∃ q : Profile A μ, ∀ p : Profile A κ, elem (bundle a p hl) H → p.Below q := by
  obtain ⟨C,h⟩ := has_chart a H
  obtain ⟨q,hq⟩ := summarize a hμ h hH
  refine ⟨q,?_⟩
  rintro p ⟨e⟩
  apply Profile.of_maps
  intro t
  have : Infinite κ.out := infinite_iff.mpr (by rw [mk_out]; exact a.large.trans hl)
  let r : κ.out := Classical.choice inferInstance
  let i : Index p := (.inr t,r)
  obtain ⟨j,⟨f⟩⟩ := class_map (chart a p) C e i
  obtain ⟨s,⟨g⟩⟩ := hq j
  exact ⟨s,⟨g.comp f⟩⟩

include a hl hm in
theorem upper_map (B : Theory.ModelType.{u,u,u} (sumTheory a)) (hB : #B = κ) :
    ∃ p : Profile A κ, ∀ q : Profile A μ, p.Below q → elem B (bundle a q (hl.trans hm)) := by
  obtain ⟨C,h⟩ := has_chart a B
  obtain ⟨p,hp⟩ := summarize a hl h hB
  refine ⟨p,fun q hq => ?_⟩
  have perClass (i : C.I) : ∃ t : q.support, Nonempty (C.X i ↪ₑ[L] q.coord t) := by
    obtain ⟨s,⟨f⟩⟩ := hp i
    obtain ⟨t,_,⟨g⟩⟩ := hq s
    exact ⟨t,⟨g.comp f⟩⟩
  choose t ht using perClass
  have bound : #C.I ≤ #μ.out := by rw [mk_out]; exact C.size_index.trans (hB.le.trans hm)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp bound
  let r : C.I → Index q := fun i => (.inr (t i),e i)
  have ir : Function.Injective r := fun _ _ he => e.injective (congrArg Prod.snd he)
  exact assemble a.positive h (rich a q (hl.trans hm)) r ir (fun i => (ht i).some)

include a hl hm in
theorem family_iff (I : Type u) :
    Covers (sumTheory a) κ μ elem I ↔
      ∃ F : I → Profile A μ, ∀ p : Profile A κ, ∃ i, p.Below (F i) := by
  constructor
  · rintro ⟨H,hH,h⟩
    choose F hF using fun i => lower_map a hl (H i) (hH i) (hl.trans hm)
    refine ⟨F,fun p => ?_⟩
    obtain ⟨i,hi⟩ := h (bundle a p hl) (total_size a p hl)
    exact ⟨i,hF i p hi⟩
  · rintro ⟨F,hF⟩
    refine ⟨fun i => bundle a (F i) (hl.trans hm),fun i => total_size a (F i) (hl.trans hm),?_⟩
    intro B hB
    obtain ⟨p,hp⟩ := upper_map a hl hm B hB
    obtain ⟨i,hi⟩ := hF p
    exact ⟨i,hp _ hi⟩

omit [L.IsRelational] in
include a hl in
theorem plus_bound : (Plus L).card ≤ κ := by
  rw [Plus,card_sum,lift_uzero]
  exact add_le_of_le (a.large.trans hl) hl
    ((lift_le_aleph0.mpr mk_le_aleph0).trans (a.large.trans hl))

include a hl hm in
/-- Equation (7), with existence and attainment of the minimum. -/
theorem product_minimum :
    IsLeast (ProductSizes A κ μ) (univ (sumTheory a) κ μ) := by
  have low : ∀ χ ∈ ProductSizes A κ μ, univ (sumTheory a) κ μ ≤ χ := by
    rintro χ ⟨Q,rfl,hQ⟩
    refine csInf_le' ⟨Q,rfl,(family_iff a hl hm Q).mpr ⟨Subtype.val,?_⟩⟩
    intro p
    obtain ⟨q,hq,h⟩ := hQ p
    exact ⟨⟨q,hq⟩,h⟩
  refine ⟨?_,fun _ h => low _ h⟩
  have ne := cover_exists (sumTheory a) (a.large.trans hl) (plus_bound a hl) hm
  obtain ⟨I,hI,H⟩ := csInf_mem ne
  obtain ⟨F,hF⟩ := (family_iff a hl hm I).mp H
  have ok : ∀ p : Profile A κ, ∃ q ∈ Set.range F, p.Below q := by
    intro p
    obtain ⟨i,hi⟩ := hF p
    exact ⟨F i,⟨i,rfl⟩,hi⟩
  exact ⟨Set.range F,le_antisymm (mk_range_le.trans hI.le)
    (low _ ⟨_,rfl,ok⟩),ok⟩

omit [L.IsRelational] in
include a hl in
theorem point_model (t : Point A) : ∃ M : Theory.ModelType.{u,u,u} t.val, #M = κ := by
  obtain ⟨M⟩ := t.property.2.1
  have hi := L.model_infiniteTheory_iff.mp
    (M.is_model.mono (a.inf.trans t.property.1))
  exact Theory.exists_model_card_eq ⟨M,hi⟩ κ (a.large.trans hl) (lift_le.mpr hl)

omit [L.IsRelational] in
include a hl in
theorem one_coordinate (t : Point A) (B : Theory.ModelType.{u,u,u} t.val) (hB : #B = κ) :
    ∃ p : Profile A κ, ∃ s : p.support, s.val = t ∧ Nonempty (B ↪ₑ[L] p.coord s) := by
  obtain ⟨x,hx⟩ := on_domain B hB
  let S : Set (Point A) := {t}
  have sm : #S ≤ κ := by rw [mk_singleton]; exact one_le_aleph0.trans (a.large.trans hl)
  let F : ∀ s : S, On s.val.val κ := fun s =>
    Eq.mpr (congrArg (fun y : Point A => On y.val κ) (show s.val = t from s.property)) x
  let p : Profile A κ := ⟨S,sm,F⟩
  exact ⟨p,⟨t,rfl⟩,rfl,hx⟩

omit [L.IsRelational] in
include a hl in
theorem full_profile :
    (∃ q : Profile A κ, ∀ p : Profile A κ, p.Below q) ↔
      #(Point A) ≤ κ ∧ ∀ t : Point A, κ ∈ spectrum t.val := by
  classical
  have hk := a.large.trans hl
  constructor
  · rintro ⟨q,hq⟩
    have single (t : Point A) (B : Theory.ModelType.{u,u,u} t.val) (hB : #B = κ) :
        ∃ s : q.support, s.val = t ∧ Nonempty (B ↪ₑ[L] q.coord s) := by
      obtain ⟨p,i,hi,⟨f⟩⟩ := one_coordinate a hl t B hB
      obtain ⟨s,e,⟨g⟩⟩ := hq p i
      exact ⟨s,e.symm.trans hi,⟨g.comp f⟩⟩
    have all (t : Point A) : ∃ s : q.support, s.val = t := by
      obtain ⟨B,hB⟩ := point_model a hl t
      obtain ⟨s,hs,_⟩ := single t B hB
      exact ⟨s,hs⟩
    refine ⟨(mk_le_of_surjective (f := fun t : q.support => t.val) all).trans q.small,fun t => ?_⟩
    obtain ⟨s,rfl⟩ := all t
    refine ⟨hk,(singleton_cover hk hl le_rfl (point_model a hl s.val)).mpr
      ⟨q.coord s,(q.val s).size,?_⟩⟩
    intro B hB
    obtain ⟨i,e,h⟩ := single s.val B hB
    have : i = s := Subtype.ext e
    subst i
    exact h
  · rintro ⟨hs,h⟩
    have per (t : Point A) : ∃ x : On t.val κ,
        ∀ B : Theory.ModelType.{u,u,u} t.val, #B = κ → elem B x.obj := by
      obtain ⟨J,hJ,hcov⟩ := (singleton_cover hk hl le_rfl (point_model a hl t)).mp (h t).2
      obtain ⟨x,⟨e⟩⟩ := on_domain J hJ
      exact ⟨x,fun B hb => ⟨e.comp (hcov B hb).some⟩⟩
    choose F hF using per
    let q : Profile A κ := ⟨Set.univ,by rw [mk_univ]; exact hs,fun s => F s.val⟩
    exact ⟨q,fun p t => ⟨⟨t.val,Set.mem_univ _⟩,rfl,hF _ (p.coord t) (p.val t).size⟩⟩

include a hl in
/-- Equation (8), including the support obstruction. -/
theorem spectrum_product :
    κ ∈ spectrum (sumTheory a) ↔ #(Point A) ≤ κ ∧ ∀ t : Point A, κ ∈ spectrum t.val := by
  have hk := a.large.trans hl
  have hb : ∃ B : Theory.ModelType.{u,u,u} (sumTheory a), #B = κ :=
    ⟨bundle a (Profile.blank A κ) hl,total_size a _ hl⟩
  rw [← full_profile a hl]
  constructor
  · intro h
    obtain ⟨J,hJ,hcov⟩ := (singleton_cover hk (plus_bound a hl) le_rfl hb).mp h.2
    obtain ⟨q,hq⟩ := lower_map a hl J hJ hl
    exact ⟨q,fun p => hq p (hcov _ (total_size a p hl))⟩
  · rintro ⟨q,hq⟩
    refine ⟨hk,(singleton_cover hk (plus_bound a hl) le_rfl hb).mpr
      ⟨bundle a q hl,total_size a _ hl,?_⟩⟩
    intro B hB
    obtain ⟨p,hp⟩ := upper_map a hl le_rfl B hB
    exact hp _ (hq p)

include a hl hm in
theorem theorem4 :
    univ (sumTheory a) κ μ = sInf (ProductSizes A κ μ) ∧
    (κ ∈ spectrum (sumTheory a) ↔ #(Point A) ≤ κ ∧ ∀ t : Point A, κ ∈ spectrum t.val) :=
  ⟨(product_minimum a hl hm).csInf_eq.symm,spectrum_product a hl⟩
end LeastSpectrum.Sums

end

/-!
## The closed families of Section 5

We use the sentence basis for the logic topology. A family is closed
exactly when each outside theory contains a sentence that occurs in
none of the theories in the family. We identify the index space of the
product with the closed family by an explicit equivalence.
-/
noncomputable section
namespace LeastSpectrum.Sums
open FirstOrder FirstOrder.Language Cardinal
universe u

variable {L : Language.{u,u}} {A : L.Theory}

abbrev InfinitePoint (L : Language.{u,u}) := Point L.infiniteTheory

def LogicClosed (X : Set (InfinitePoint L)) : Prop :=
  ∀ t, t ∉ X → ∃ p : L.Sentence, p ∈ t.val ∧ ∀ s ∈ X, p ∉ s.val

def common (X : Set (InfinitePoint L)) : L.Theory :=
  {p | ∀ t ∈ X, p ∈ t.val}

theorem excludes {t : InfinitePoint L} {p : L.Sentence} (h : p ∈ t.val) :
    p.not ∉ t.val := by
  obtain ⟨M⟩ := t.property.2.1
  intro hn
  exact (Sentence.realize_not M).mp (t.val.realize_sentence_of_mem hn)
    (t.val.realize_sentence_of_mem h)

theorem closed_extensions (A : L.Theory) :
    LogicClosed {t : InfinitePoint L | A ⊆ t.val} := by
  intro t ht
  change ¬ A ⊆ t.val at ht
  obtain ⟨p,hp,hn⟩ := Set.not_subset.mp ht
  exact ⟨p.not,(t.property.2.mem_or_not_mem p).resolve_left hn,
    fun s hs => excludes (t := s) (hs hp)⟩

variable {X : Set (InfinitePoint L)}

theorem closed_iff : LogicClosed X ↔ ∀ t : InfinitePoint L, t ∈ X ↔ common X ⊆ t.val := by
  constructor
  · intro hc t
    refine ⟨fun ht _ hp => hp t ht,?_⟩
    intro sub
    by_contra hn
    obtain ⟨p,hp,h⟩ := hc t hn
    exact excludes (t := t) hp (sub (show p.not ∈ common X from
      fun s hs => (s.property.2.mem_or_not_mem p).resolve_left (h s hs)))
  · intro h
    have e : X = {t : InfinitePoint L | common X ⊆ t.val} := Set.ext h
    exact e.symm ▸ closed_extensions (common X)

theorem common_inf (X : Set (InfinitePoint L)) : L.infiniteTheory ⊆ common X :=
  fun _ hp t _ => t.property.1 hp

theorem setup_common (hx : X.Nonempty) (hp : Positive L) (hl : ℵ₀ ≤ L.card) :
    Setup (common X) := by
  obtain ⟨t,ht⟩ := hx
  exact ⟨hp,hl,t.property.2.1.mono (fun _ h => h t ht),common_inf X⟩

/-- The index types agree, with exactly the same theory at each point. -/
def closed_index (hc : LogicClosed X) : Point (common X) ≃ X where
  toFun t :=
    let s : InfinitePoint L := ⟨t.val,(common_inf X).trans t.property.1,t.property.2⟩
    ⟨s,((closed_iff.mp hc) s).mpr t.property.1⟩
  invFun s := ⟨s.val.val,((closed_iff.mp hc) s.val).mp s.property,s.val.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem spectrum_closed [L.IsRelational] (hc : LogicClosed X) (hx : X.Nonempty)
    (hp : Positive L) (hl : ℵ₀ ≤ L.card) {κ : Cardinal.{u}} (hk : L.card ≤ κ) :
    κ ∈ spectrum (sumTheory (setup_common hx hp hl)) ↔
      #X ≤ κ ∧ ∀ t ∈ X, κ ∈ spectrum t.val := by
  rw [spectrum_product _ hk,Cardinal.mk_congr (closed_index hc)]
  exact and_congr_right fun _ => ⟨fun h t ht => h ((closed_index hc).symm ⟨t,ht⟩),
    fun h t => h _ ((closed_index hc) t).property⟩

end LeastSpectrum.Sums

end

/-!
## Uniform relational presentations

For every infinite bound k we use k predicates of each positive arity.
An (n+1)-ary predicate can name any formula in n variables, ignoring
its first argument. This includes sentences. Every formula of the
expanded language has a translation back into the original language.
All original function symbols, including constants, are allowed.
-/
noncomputable section
namespace LeastSpectrum.Bounded
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Sums
universe u v w z t

def Big (k : Cardinal.{u}) : Language.{u,u} :=
  ⟨fun _ => PEmpty, fun n => Fin n × k.out⟩
instance (k : Cardinal.{u}) : (Big k).IsRelational := fun _ => inferInstanceAs (IsEmpty PEmpty)

variable {k μ : Cardinal.{u}} {L : Language.{v,w}} {B : Type z} {D : Type t}
  {α : Type*} {n : ℕ}

theorem big_card (hk : ℵ₀ ≤ k) : (Big k).card = k := by
  apply le_antisymm
  · have zero : IsEmpty (Σ n,(Big k).Functions n) := ⟨fun i => isEmptyElim i.2⟩
    rw [Language.card,Language.Symbols,mk_sum,mk_eq_zero,lift_zero,zero_add,lift_id,mk_sigma]
    have hn (n : ℕ) : #((Big k).Relations n) ≤ k := by
      change #(Fin n × k.out) ≤ k
      rw [mk_prod,lift_uzero,mk_out]
      exact mul_le_of_le hk ((lift_le_aleph0.mpr mk_le_aleph0).trans hk) le_rfl
    refine (sum_le_sum _ (fun _ => k) hn).trans ?_
    rw [sum_const,mk_nat,lift_aleph0,lift_uzero]
    exact mul_le_of_le hk hk le_rfl
  · let f : k.out → (Big k).Symbols := fun r => .inr ⟨1,0,r⟩
    have hf : Function.Injective f := by
      intro x y he
      have h := eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2
      exact (Prod.mk.inj h).2
    exact (mk_out k).symm.le.trans (mk_le_of_injective hf)

theorem big_positive (k : Cardinal.{u}) : Positive (Big k) :=
  fun {_} r => Nat.zero_lt_of_lt r.1.isLt

theorem setup (hk : ℵ₀ ≤ k) : Setup (Big k).infiniteTheory where
  positive := big_positive k
  large := (big_card hk).symm ▸ hk
  sat := by
    let _ := Language.Inhabited.trivialStructure (Big k) (α := ℕ)
    exact Theory.Model.isSatisfiable ℕ
  inf := Set.Subset.rfl

/-- An assignment of different names to the formulas at each arity. -/
abbrev Codes (L : Language.{v,w}) (k : Cardinal.{u}) := ∀ n : ℕ, L.Formula (Fin n) ↪ k.out

theorem codes_exist (hk : ℵ₀ ≤ k) (hl : lift.{u} L.card ≤ lift.{max v w} k) :
    Nonempty (Codes L k) := by
  have one (n : ℕ) : Nonempty (L.Formula (Fin n) ↪ k.out) := by
    have h : #(L.Formula (Fin n)) ≤ #(Σ i, L.BoundedFormula (Fin n) i) :=
      mk_le_of_injective (@sigma_mk_injective ℕ (fun i => L.BoundedFormula (Fin n) i) 0)
    apply lift_mk_le'.mp
    rw [mk_out]
    refine (lift_le.mpr (h.trans BoundedFormula.card_le)).trans ?_
    rw [lift_max,lift_aleph0,lift_add,lift_uzero]
    have hi := aleph0_le_lift.{u,max v w}.mpr hk
    exact max_le hi (add_le_of_le hi
      ((lift_le_aleph0.mpr (lift_le_aleph0.mpr mk_le_aleph0)).trans hi) hl)
  exact ⟨fun n => (one n).some⟩

variable (c : Codes L k)

def sym (p : L.Formula (Fin n)) : (Big k).Relations (n+1) := (0,c n p)

def named (r : (Big k).Relations (n+1)) : L.Formula (Fin n) :=
  Function.invFun (c n) r.2

@[simp] theorem named_sym (p : L.Formula (Fin n)) : named c (sym c p) = p :=
  Function.leftInverse_invFun (c n).injective p

@[instance_reducible] def expansion (B : Type z) [L.Structure B] : (Big k).Structure B where
  RelMap {n} r x := match n,r,x with
    | 0,r,_ => r.1.elim0
    | n+1,r,x => (named c r).Realize (x ∘ Fin.succ)

def translated : {m : ℕ} → (Big k).BoundedFormula α m → L.BoundedFormula α m
  | _, .falsum => .falsum
  | _, .equal x y => .equal (var (name x)) (var (name y))
  | _, @BoundedFormula.rel _ _ _ 0 r _ => r.1.elim0
  | _, @BoundedFormula.rel _ _ _ (_n+1) r ts =>
    BoundedFormula.relabel (fun i => name (ts i.succ)) (named c r)
  | _, .imp p q => .imp (translated p) (translated q)
  | _, .all p => .all (translated p)

theorem translate_iff [L.Structure B] (p : (Big k).BoundedFormula α n) (x : α → B)
    (y : Fin n → B) :
    let _ := expansion c B
    (translated c p).Realize x y ↔ p.Realize x y := by
  intro _
  induction p with
  | falsum => rfl
  | equal a b =>
    simp only [translated,BoundedFormula.Realize,Term.realize_var,name_eval]
  | @rel m l r ts =>
    cases l with
    | zero => exact r.1.elim0
    | succ l =>
      rw [translated,BoundedFormula.realize_relabel,BoundedFormula.Realize]
      change _ ↔ (named c r).Realize ((fun i => (ts i).realize (Sum.elim x y)) ∘ Fin.succ)
      simp only [Formula.Realize,name_eval,Fin.castAdd_zero,Fin.cast_refl,Function.comp_id]
      rw [Subsingleton.elim (y ∘ (Fin.natAdd m : Fin 0 → Fin m)) default]
      rfl
  | imp p q ip iq => simp only [translated,BoundedFormula.Realize,ip,iq]
  | all p ih => simp only [translated,BoundedFormula.Realize,ih]

theorem expansion_equiv [L.Structure B] [L.Structure D] (h : B ≅[L] D) :
    let _ := expansion c B
    let _ := expansion c D
    B ≅[Big k] D := by
  intro _ _
  apply elementarilyEquivalent_iff.mpr
  intro p
  exact (translate_iff c p default default).symm.trans
    ((h.realize_sentence (translated c p)).trans (translate_iff c p default default))

def atom (a : Fact L B) (d : B) : (Big k).Formula B :=
  (sym c a.p).formula (var ∘ Fin.cons d a.x)

theorem atom_iff [L.Structure D] (a : Fact L B) (d : B) (x : B → D) :
    let _ := expansion c D
    (atom c a d).Realize x ↔ a.form.Realize x := by
  intro _
  rw [atom,Formula.realize_rel,Fact.form,Formula.realize_relabel]
  change (named c (sym c a.p)).Realize ((fun i => x ((Fin.cons d a.x : Fin (a.n+1) → B) i)) ∘ Fin.succ) ↔ _
  rw [named_sym]
  simp only [Function.comp_def,Fin.cons_succ]

/-- Every embedding between models of the expanded theory is elementary.
On nonempty domains every finite-variable formula is equivalent to an
atom with a dummy argument. -/
theorem atom_equiv [L.Structure B] (p : (Big k).Formula (Fin n)) (x : Fin n → B) (d : B) :
    let _ := expansion c B
    p.Realize x ↔ RelMap (sym c (translated c p)) (Fin.cons d x) := by
  intro _
  have h : Formula.Realize (translated c p) x ↔ p.Realize x := translate_iff c p x default
  rw [← h]
  change Formula.Realize (translated c p) x ↔
    (named c (sym c (translated c p))).Realize ((Fin.cons d x : Fin (n+1) → B) ∘ Fin.succ)
  rw [named_sym]
  simp only [Function.comp_def,Fin.cons_succ]

end LeastSpectrum.Bounded

end

/-!
## Reduction to a single coordinate

Every theory in the given language bound is dominated by one completion
in the fixed relational language. The proof uses the elementary diagram
of a target model, with one name for every element of the relational host.
-/
noncomputable section
namespace LeastSpectrum.Bounded
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Sums
universe u v w z t s
variable {k : Cardinal.{u}} {κ μ : Cardinal.{s}} {L : Language.{v,w}} {T : L.Theory} {M : Type z}
    {B : Type u} {H : Type u} {n : ℕ}

variable (c : Codes L k)

abbrev codedTheory (M : Type z) [L.Structure M] :=
  @Language.completeTheory (Big k) M (expansion c M)

def point (M : Type z) [L.Structure M] [Infinite M] : Point (Big k).infiniteTheory := by
  let _ := expansion c M
  exact ⟨codedTheory c M,Theory.model_iff_subset_completeTheory.mp
    (inferInstance : M ⊨ (Big k).infiniteTheory),completeTheory.isMaximal _ _⟩

def ax (p : (Big k).Formula (Fin n)) : (Big k).Formula (Option (Fin n)) :=
  let t : Fin (n+1) → Option (Fin n) := Fin.cons none some
  (p.relabel some).iff ((sym c (translated c p)).formula (var ∘ t))

theorem ax_iff (p : (Big k).Formula (Fin n)) {V : Type*} [(Big k).Structure V]
    (f : Option (Fin n) → V) :
    (ax c p).Realize f ↔ (p.Realize (f ∘ some) ↔
      RelMap (sym c (translated c p)) (Fin.cons (f none) (f ∘ some))) := by
  let t : Fin (n+1) → Option (Fin n) := Fin.cons none some
  change ((p.relabel some).iff ((sym c (translated c p)).formula (var ∘ t))).Realize f ↔ _
  rw [Formula.realize_iff,Formula.realize_relabel,Formula.realize_rel]
  simp only [Function.comp_apply,Term.realize_var]
  have e : (fun i => f (t i)) = (Fin.cons (f none) (f ∘ some) : Fin (n+1) → V) :=
    Fin.comp_cons f none some
  rw [e]

theorem atom_models (M : Type z) [L.Structure M] [Nonempty M] {H : Type t}
    [(Big k).Structure H] [H ⊨ codedTheory c M] [Nonempty H]
    (p : (Big k).Formula (Fin n)) (x : Fin n → H) (d : H) :
    p.Realize x ↔ RelMap (sym c (translated c p)) (Fin.cons d x) := by
  let _ := expansion c M
  let q := ax c p
  have h : H ≅[Big k] M := elementarilyEquivalent_iff.mpr (realize_iff_of_model_completeTheory M H)
  have he (f : Option (Fin n) → H) : q.Realize f := by
    by_contra hn
    obtain ⟨g,hg⟩ := transfer h q.not ⟨f,Formula.realize_not.mpr hn⟩
    exact Formula.realize_not.mp hg ((ax_iff c p g).mpr (atom_equiv c p _ _))
  let f := fun i : Option (Fin n) => i.elim d x
  exact (ax_iff c p f).mp (he f)

theorem elementary_of_embedding (M : Type z) [L.Structure M] [Nonempty M]
    (B H : Theory.ModelType.{u,u,s} (codedTheory c M)) (e : B ↪[Big k] H) :
    ∃ f : B ↪ₑ[Big k] H, (f : B → H) = e := by
  let d : B := Classical.choice inferInstance
  refine ⟨⟨e,?_⟩,rfl⟩
  intro n p x
  rw [atom_models c M p _ (e d),atom_models c M p _ d,← Fin.comp_cons]
  exact e.map_rel _ _

theorem host (M : Type z) [L.Structure M] [M ⊨ T] [Infinite M]
    (H : Theory.ModelType.{u,u,s} (codedTheory c M))
    (hl : lift.{s} L.card ≤ lift.{max v w} #H) :
    ∃ J : Theory.ModelType.{v,w,s} T, #J = #H ∧ ∃ x : H → J,
      ∀ a : Fact L H, ∀ d : H, (atom c a d).Realize id → a.form.Realize x := by
  let _ := expansion c M
  have he : H ≅[Big k] M := elementarilyEquivalent_iff.mpr (realize_iff_of_model_completeTheory M H)
  have : Infinite H := he.infinite_iff.mpr inferInstance
  let I := {a : Fact L H × H // (atom c a.1 a.2).Realize id}
  have fin (s : Finset I) : ∃ v : H → M, ∀ i ∈ s, i.val.1.form.Realize v := by
    let p := Formula.iInf (fun i : s => atom c i.val.val.1 i.val.val.2)
    obtain ⟨v,hv⟩ := transfer he p ⟨id,Formula.realize_iInf.mpr fun i => i.val.property⟩
    exact ⟨v,fun i hi => (atom_iff c i.val.1 i.val.2 v).mp
      (Formula.realize_iInf.mp hv ⟨i,hi⟩)⟩
  obtain ⟨J,hJ,x,hx⟩ := realize_family (T := T) M _ (aleph0_le_mk H) hl le_rfl
    (fun i : I => i.val.1.form) fin
  exact ⟨J,hJ,x,fun a d ha => hx ⟨(a,d),ha⟩⟩

theorem converts (M : Type z) [L.Structure M] [Infinite M] [M ⊨ T] (ht : T.IsComplete)
    (hl : lift.{s} L.card ≤ lift.{max v w} μ) {I : Type s}
    (hc : Covers (codedTheory c M) κ μ elem I) : Covers T κ μ elem I := by
  obtain ⟨F,hF,h⟩ := hc
  choose J hJ x hx using fun i => host (T := T) c M (F i) (by rw [hF]; exact hl)
  refine ⟨J,fun i => (hJ i).trans (hF i),?_⟩
  intro B hB
  let _ := expansion c B
  let _ := expansion c M
  have hbm : B ≅[Big k] M := expansion_equiv c (equiv_of_complete ht B M)
  have : B ⊨ codedTheory c M := hbm.theory_model_iff.mpr model_completeTheory
  let B' := Theory.ModelType.of (codedTheory c M) B
  obtain ⟨i,⟨e⟩⟩ := h B' hB
  refine ⟨i,elementary_of_truth (x i ∘ e) ?_⟩
  intro n p a ha
  let d : B := Classical.choice inferInstance
  have orig : (atom c (Fact.mk n p a) d).Realize id :=
    (atom_iff c _ _ _).mpr (Formula.realize_relabel.mpr ha)
  have ht' : (atom c (Fact.mk n p (e ∘ a)) (e d)).Realize id := by
    simp only [atom,Formula.realize_rel,Function.comp_apply,Term.realize_var,id_eq] at orig ⊢
    change RelMap (sym c p) (Fin.cons (e d) (e ∘ a))
    erw [← Fin.comp_cons]
    exact (e.map_rel _ _).mpr orig
  have result := hx i ⟨n,p,e ∘ a⟩ (e d) ht'
  rw [Fact.form,Formula.realize_relabel] at result
  exact result

theorem coordinate_le {K : Language.{u,u}} [K.IsRelational] {A : K.Theory} (a : Setup A) {κ μ : Cardinal.{u}} (hl : K.card ≤ κ) (hm : κ ≤ μ)
    (t : Point A) : univ t.val κ μ ≤ univ (sumTheory a) κ μ := by
  have ne := cover_exists (sumTheory a) (a.large.trans hl) (plus_bound a hl) hm
  obtain ⟨I,hI,H⟩ := csInf_mem ne
  obtain ⟨F,hF⟩ := (family_iff a hl hm I).mp H
  obtain ⟨defaultM,hM⟩ := point_model a (hl.trans hm) t
  classical
  have each (i : I) : ∃ J : Theory.ModelType.{u,u,u} t.val, #J = μ ∧
      ∀ s : (F i).support, s.val = t → Nonempty ((F i).coord s ↪ₑ[K] J) := by
    by_cases h : t ∈ (F i).support
    · let s : (F i).support := ⟨t,h⟩
      refine ⟨(F i).coord s,((F i).val s).size,?_⟩
      intro r e
      have : r = s := Subtype.ext e
      subst r
      exact ⟨ElementaryEmbedding.refl _ _⟩
    · exact ⟨defaultM,hM,fun s he => (h (he ▸ s.property)).elim⟩
  choose J hJ d using each
  refine csInf_le' ⟨I,hI,J,hJ,?_⟩
  intro B hB
  obtain ⟨p,s,hs,⟨e⟩⟩ := one_coordinate a hl t B hB
  obtain ⟨i,hi⟩ := hF p
  obtain ⟨r,er,⟨f⟩⟩ := hi s
  exact ⟨i,⟨((d i r (er.symm.trans hs)).some.comp f).comp e⟩⟩

abbrev universalTheory (hk : ℵ₀ ≤ k) := sumTheory (setup hk)

theorem bound_all {κ μ : Cardinal.{u}} (hk : ℵ₀ ≤ k) (hl : k ≤ κ) (hm : κ ≤ μ)
    (hc : lift.{u} L.card ≤ lift.{max v w} k)
    (ht : T.IsComplete) (hi : ∃ M : Theory.ModelType.{v,w,max v w} T, Infinite M) :
    univ T κ μ ≤ univ (universalTheory hk) κ μ := by
  obtain ⟨M,hM⟩ := hi
  obtain ⟨d⟩ := codes_exist hk hc
  have hb : (Big k).card ≤ κ := (big_card hk).le.trans hl
  refine le_trans ?_ (coordinate_le (setup hk) hb hm (point d M))
  have ne := cover_exists (codedTheory d M) (hk.trans hl) hb hm
  obtain ⟨I,hI,H⟩ := csInf_mem ne
  exact csInf_le' ⟨I,hI,converts d M ht (hc.trans (lift_le.mpr (hl.trans hm))) H⟩

end LeastSpectrum.Bounded

end

/-!
## Consequences of the two comparison theorems

The universal product attains the maximum at each fixed infinite
language bound. At the countable bound it agrees with Theorem 1.
We compute the size of the space of completions and the small-host
lower bound, which is sharp for countable inputs.
-/
noncomputable section
namespace LeastSpectrum
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Sums
universe u

/-- The witness theory is literally the theory of a graph on ℕ. -/
theorem countable_witness (g : ℕ) :
    ∃ G : SimpleGraph ℕ, @Language.completeTheory Language.graph ℕ G.structure = graphTheory g := by
  let c := witness g
  let _ := c.code.G.structure
  have : Infinite c.code.V := c.infinite
  have : Countable c.code.V := c.code.countable
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_eq_aleph0 c.code.V).trans mk_nat.symm)
  let _ : Language.graph.Structure ℕ := e.inducedStructure
  have he : c.code.V ≅[Language.graph] ℕ :=
    e.inducedStructureEquiv.toElementaryEmbedding.elementarilyEquivalent
  have : ℕ ⊨ Theory.simpleGraph := he.theory_model_iff.mp (simpleGraph_model c.code.G)
  refine ⟨simpleGraphOfStructure ℕ,?_⟩
  rw [structure_simpleGraphOfStructure]
  exact he.completeTheory_eq.symm

namespace Bounded
variable {k κ μ : Cardinal.{u}}

theorem universal_card (hk : ℵ₀ ≤ k) : (Plus (Big k)).card ≤ k :=
  plus_bound (setup hk) (big_card hk).le

theorem universal_inf (hk : ℵ₀ ≤ k) :
    ∃ M : Theory.ModelType.{u,u,u} (universalTheory hk), Infinite M :=
  ⟨bundle (setup hk) (Profile.blank _ k) (big_card hk).le,
    space_infinite (setup hk) _ (big_card hk).le⟩

theorem bounded_maximum (hk : ℵ₀ ≤ k) (hl : k ≤ κ) (hm : κ ≤ μ) :
    IsGreatest {χ | ∃ (L : Language.{u,u}) (T : L.Theory), L.card ≤ k ∧ T.IsComplete ∧
      (∃ M : Theory.ModelType.{u,u,u} T, Infinite M) ∧ univ T κ μ = χ}
      (univ (universalTheory hk) κ μ) := by
  refine ⟨⟨Plus (Big k),universalTheory hk,universal_card hk,sum_complete _,universal_inf hk,rfl⟩,?_⟩
  rintro χ ⟨L,T,hL,hT,hI,rfl⟩
  exact bound_all hk hl hm (lift_le.mpr hL) hT hI

theorem agrees_graph (g : ℕ) (hl : ℵ₀ ≤ κ) (hm : κ ≤ μ) :
    univ (graphTheory g) κ μ = univ (universalTheory (k := (ℵ₀ : Cardinal.{u})) le_rfl) κ μ := by
  let h0 : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ := le_rfl
  have el : Eligible (universalTheory h0) :=
    ⟨mk_le_aleph0_iff.mp (universal_card h0),sum_complete _,universal_inf h0⟩
  have eg := (witness g).eligible
  exact le_antisymm (bound_all h0 hl hm (count_bound Language.graph h0) eg.2.1 eg.2.2)
    (maximal (witness g) el hl hm)

/-- A family of independent choices for the unary symbols. -/
@[instance_reducible] def bits (s : Set k.out) : (Big k).Structure ℕ where
  RelMap r _ := r.2 ∈ s

def bitPoint (s : Set k.out) : Point (Big k).infiniteTheory := by
  let _ := bits s
  exact ⟨(Big k).completeTheory ℕ,Theory.model_iff_subset_completeTheory.mp
    (inferInstance : ℕ ⊨ (Big k).infiniteTheory),completeTheory.isMaximal _ _⟩

theorem bitPoint_inj (k : Cardinal.{u}) : Function.Injective (bitPoint (k := k)) := by
  classical
  intro s t e
  ext i
  let r : (Big k).Relations 1 := (0,i)
  let p : (Big k).Formula Unit := r.formula₁ (var ())
  have test (b : Set k.out) : p.exClosure ∈ (bitPoint b).val ↔ i ∈ b := by
    let _ := bits b
    change ℕ ⊨ p.exClosure ↔ _
    rw [close_iff]
    exact ⟨fun ⟨x,h⟩ => Formula.realize_rel₁.mp h,
      fun h => ⟨fun _ => 0,Formula.realize_rel₁.mpr h⟩⟩
  rw [← test s,← test t,e]

theorem points_card (hk : ℵ₀ ≤ k) : #(Point (Big k).infiniteTheory) = 2 ^ k := by
  apply le_antisymm
  · have h : #(Big k).Sentence ≤ #(Σ n, (Big k).BoundedFormula Empty n) :=
      mk_le_of_injective (@sigma_mk_injective ℕ (fun n => (Big k).BoundedFormula Empty n) 0)
    refine (mk_subtype_le _).trans ?_
    rw [Language.Theory,mk_set]
    apply power_le_power_left (by exact two_ne_zero)
    refine h.trans (BoundedFormula.card_le.trans ?_)
    rw [mk_empty,lift_zero,zero_add,lift_uzero,big_card hk]
    exact max_le hk le_rfl
  · have h := mk_le_of_injective (bitPoint_inj k)
    rwa [mk_set,mk_out] at h

theorem support_bound {L : Language.{u,u}} {A : L.Theory} (a : Setup A)
    (hl : L.card ≤ κ) (hm : κ ≤ μ) (hc : μ < #(Point A))
    {χ : Cardinal.{u}} (h : χ ∈ ProductSizes A κ μ) : #(Point A) ≤ χ := by
  classical
  obtain ⟨Q,rfl,hQ⟩ := h
  let F : (Σ q : Q, q.val.support) → Point A := fun p => p.2.val
  have hs : Function.Surjective F := by
    intro t
    obtain ⟨B,hB⟩ := point_model a hl t
    obtain ⟨p,i,hi,_⟩ := one_coordinate a hl t B hB
    obtain ⟨q,hq,d⟩ := hQ p
    obtain ⟨j,e,_⟩ := d i
    exact ⟨⟨⟨q,hq⟩,j⟩,e.symm.trans hi⟩
  have b : #(Point A) ≤ max (#Q) μ :=
    (mk_le_of_surjective hs).trans (sigma_bound
      (((a.large.trans hl).trans hm).trans (le_max_right _ _)) (le_max_left _ _)
      (fun q => q.val.small.trans (le_max_right _ _)))
  exact (le_max_iff.mp b).resolve_right (not_le.mpr hc)

theorem lower_power (hk : ℵ₀ ≤ k) (hl : k ≤ κ) (hm : κ ≤ μ) (hc : μ < 2 ^ k) :
    2 ^ k ≤ univ (universalTheory hk) κ μ := by
  rw [← points_card hk] at hc ⊢
  have h := (big_card hk).le.trans hl
  exact support_bound (setup hk) h hm hc (product_minimum (setup hk) h hm).1

theorem graph_small_hosts (g : ℕ) (hl : ℵ₀ ≤ κ) (hm : κ ≤ μ) (hc : μ < 2 ^ ℵ₀) :
    2 ^ ℵ₀ ≤ number (graphTheory g) κ μ weak := by
  obtain ⟨h1,h2⟩ := equalities (witness g) hl hm
  exact (lower_power le_rfl hl hm hc).trans ((agrees_graph g hl hm).symm.trans (h1.trans h2).symm).le

theorem graph_structure_bound (hk : ℵ₀ ≤ κ) : #(Language.graph.Structure κ.out) ≤ 2 ^ κ := by
  let F : Language.graph.Structure κ.out → Set (κ.out × κ.out) :=
    fun s => {p | @edge κ.out s p.1 p.2}
  have hi : Function.Injective F := by
    intro s t h
    apply Language.Structure.ext
    · funext n f
      exact isEmptyElim f
    · funext n r x
      cases r
      have e : ![x 0,x 1] = x := by ext i; fin_cases i <;> rfl
      have h' : @RelMap Language.graph _ s _ adj ![x 0,x 1] ↔
          @RelMap Language.graph _ t _ adj ![x 0,x 1] :=
        Set.ext_iff.mp h (x 0,x 1)
      rw [e] at h'
      exact propext h'
  have := mk_le_of_injective hi
  rwa [mk_set,mk_prod,lift_id,mk_out,mul_eq_self hk] at this

theorem graph_upper (g : ℕ) (hk : ℵ₀ ≤ κ) (hm : κ ≤ μ) :
    univ (graphTheory g) κ μ ≤ 2 ^ κ :=
  (csInf_le' (canonical_cover (graphTheory g) hk hm)).trans
    ((mk_subtype_le _).trans (graph_structure_bound hk))

theorem countable_inputs (g : ℕ) (hm : ℵ₀ ≤ μ) (hc : μ < 2 ^ ℵ₀) :
    univ (graphTheory g) ℵ₀ μ = 2 ^ ℵ₀ := by
  obtain ⟨h1,h2⟩ := equalities (witness g) le_rfl hm
  exact le_antisymm (graph_upper g le_rfl hm) ((graph_small_hosts g le_rfl hm hc).trans
    (h1.trans h2).le)
end Bounded
end LeastSpectrum

end

/-!
## Realizing blocks of parameters

The argument for arbitrarily large universal cardinals works in any
language. At a successor stage we realize all finitely realizable
diagrams in a block of variables of the size of the current model,
with parameters from that model. A whole block can then be added to
a partial elementary map at once.
-/
noncomputable section
namespace LeastSpectrum.Limit
open FirstOrder FirstOrder.Language Cardinal
universe u
variable {L : Language.{u,u}} {T : L.Theory} {M N B X Y : Type u}

def Preserves (L : Language.{u,u}) [L.Structure M] [L.Structure N]
    (x : X → M) (y : X → N) := ∀ p : L.Formula X, p.Realize x → p.Realize y

section
universe v w
variable {K : Language.{v,w}}

def closeRight [DecidableEq Y] (p : K.Formula (X ⊕ Y)) : K.Formula X :=
  Formula.equivSentence.symm (Formula.exClosure
    (BoundedFormula.constantsVarsEquiv.symm p : K[[X]].Formula Y))

theorem closeRight_iff [DecidableEq Y] [K.Structure M] [Nonempty M]
    (p : K.Formula (X ⊕ Y)) (x : X → M) :
    (closeRight p).Realize x ↔ ∃ z : Y → M, p.Realize (Sum.elim x z) := by
  let _ := constantsOn.structure x
  let q : K[[X]].Formula Y := BoundedFormula.constantsVarsEquiv.symm p
  refine (Formula.realize_equivSentence_symm M q.exClosure x).trans ((close_iff q).trans ?_)
  apply exists_congr
  intro z
  have h : Formula.Realize (BoundedFormula.constantsVarsEquiv q) (Sum.elim x z) ↔ q.Realize z :=
    BoundedFormula.realize_constantsVarsEquiv
  unfold q at h
  rw [_root_.Equiv.apply_symm_apply] at h
  exact h.symm

end

def Extends (L : Language.{u,u}) [L.Structure M] [L.Structure N] (f : M → N) : Prop :=
  ∀ (B X : Type u) [L.Structure B] (x : X → B) (y : X → M), Preserves L x y →
    ∀ z : M → B, ∃ t : M → N, Preserves L (Sum.elim x z) (Sum.elim (f ∘ y) t)

theorem Extends.preserves [L.Structure M] [L.Structure N] {f : M → N}
    (h : Extends L f) : Preserves L (id : M → M) f := by
  obtain ⟨t,ht⟩ := h M M id id (fun _ hp => hp) id
  intro p hp
  have := ht (p.relabel Sum.inl) (Formula.realize_relabel.mpr hp)
  rw [Formula.realize_relabel] at this
  exact this

abbrev Block (L : Language.{u,u}) (M : Type u) [L.Structure M] :=
  {P : Set (L.Formula (M ⊕ M)) //
    ∀ s : Finset P, ∃ z : M → M, ∀ p ∈ s, p.val.Realize (Sum.elim id z)}

abbrev Names (L : Language.{u,u}) (M : Type u) [L.Structure M] := M ⊕ (Block L M × M)
abbrev Request (L : Language.{u,u}) (M : Type u) [L.Structure M] :=
  Σ P : Block L M, ↥P.val

def request [L.Structure M] (a : Request L M) : L.Formula (Names L M) :=
  a.2.val.relabel (Sum.map id (Prod.mk a.1))

theorem finite_blocks [L.Structure M] (s : Finset (Request L M)) :
    ∃ x : Names L M → M, ∀ a ∈ s, (request a).Realize x := by
  classical
  have each (P : Block L M) : ∃ z : M → M, ∀ p : P.val, Sigma.mk P p ∈ s →
      p.val.Realize (Sum.elim id z) := by
    let t := s.preimage (Sigma.mk P)
      (@sigma_mk_injective (Block L M) (fun P => ↥P.val) P).injOn
    obtain ⟨z,hz⟩ := P.property t
    exact ⟨z,fun p hp => hz p (Finset.mem_preimage.mpr hp)⟩
  choose z hz using each
  let x : Names L M → M := Sum.elim id (Function.uncurry z)
  refine ⟨x,?_⟩
  rintro ⟨P,p⟩ h
  have e : x ∘ Sum.map id (Prod.mk P) = Sum.elim id (z P) := by
    funext a
    cases a <;> rfl
  rw [request,Formula.realize_relabel]
  exact e.symm ▸ hz P p h

theorem block_of [L.Structure M] [Nonempty M] [L.Structure B]
    {x : X → B} {y : X → M} (h : Preserves L x y) (z : M → B) :
    ∃ P : Block L M, ∀ p : L.Formula (X ⊕ M), p.Realize (Sum.elim x z) →
      p.relabel (Sum.map y id) ∈ P.val := by
  classical
  have : Nonempty B := Nonempty.map z inferInstance
  let S := {q : L.Formula (M ⊕ M) | ∃ p : L.Formula (X ⊕ M),
    p.Realize (Sum.elim x z) ∧ q = p.relabel (Sum.map y id)}
  suffices hs : ∀ s : Finset S, ∃ t : M → M, ∀ q ∈ s, q.val.Realize (Sum.elim id t) from
    ⟨⟨S,hs⟩,fun p hp => ⟨p,hp,rfl⟩⟩
  intro s
  choose p hp ep using fun q : s => q.val.property
  let d := Formula.iInf p
  obtain ⟨t,ht⟩ := (closeRight_iff d y).mp
    (h _ ((closeRight_iff d x).mpr ⟨z,Formula.realize_iInf.mpr hp⟩))
  refine ⟨t,fun q hq => ?_⟩
  have e : Sum.elim (id : M → M) t ∘ Sum.map y id = Sum.elim y t := by
    funext i
    cases i <;> rfl
  have eq : q.val = (p ⟨q,hq⟩).relabel (Sum.map y id) := ep ⟨q,hq⟩
  rw [eq,Formula.realize_relabel,e]
  exact Formula.realize_iInf.mp ht _

theorem realizes_extends [L.Structure M] [Nonempty M] [L.Structure N] (v : Names L M → N)
    (hv : ∀ a : Request L M, (request a).Realize v) : Extends L (v ∘ Sum.inl : M → N) := by
  intro B X _ x y h z
  obtain ⟨P,hP⟩ := block_of h z
  let t : M → N := fun a => v (.inr (P,a))
  refine ⟨t,fun p hp => ?_⟩
  have h' := hv ⟨P,_,hP p hp⟩
  change ((p.relabel (Sum.map y id)).relabel (Sum.map id (Prod.mk P))).Realize v at h'
  rw [Formula.realize_relabel,Formula.realize_relabel] at h'
  have e : (v ∘ Sum.map id (Prod.mk P)) ∘ Sum.map y id = Sum.elim ((v ∘ Sum.inl) ∘ y) t := by
    funext i
    cases i <;> rfl
  rwa [e] at h'

structure Stage (T : L.Theory) where
  model : Theory.ModelType.{u,u,u} T
  inf : ℵ₀ ≤ #model
  bound : L.card ≤ #model

theorem successor (s : Stage T) : ∃ t : Stage T, ∃ f : s.model → t.model, Extends L f := by
  have : Infinite s.model := infinite_iff.mpr s.inf
  have h : #s.model ≤ #(Names L s.model) :=
    mk_le_of_injective (f := (Sum.inl : s.model → Names L s.model)) Sum.inl_injective
  obtain ⟨N,hN,v,hv⟩ := realize_family (T := T) s.model _ (s.inf.trans h)
    (lift_le.mpr (s.bound.trans h)) le_rfl request finite_blocks
  exact ⟨⟨N,(s.inf.trans h).trans hN.symm.le,(s.bound.trans h).trans hN.symm.le⟩,
    v ∘ Sum.inl,realizes_extends v hv⟩
end LeastSpectrum.Limit

end

/-!
## A common elementary target of a countable chain

We use compactness on the diagram of all facts that hold at every
sufficiently late stage. This gives a model of the size of the disjoint
union and compatible maps from all stages. No assumption on cofinality
or cardinal arithmetic beyond the language bound is needed.
-/
noncomputable section
namespace LeastSpectrum.Limit
open FirstOrder FirstOrder.Language Cardinal
universe u

variable {L : Language.{u,u}} {T : L.Theory}

structure Ladder (T : L.Theory) where
  levels : ℕ → Stage T
  step : ∀ n, (levels n).model → (levels (n+1)).model
  extends' : ∀ n, Extends L (step n)

def ladder (s : Stage T) : Ladder T :=
  let seq := Nat.rec (motive := fun _ => Stage T) s (fun _ x => (successor x).choose)
  { levels := seq
    step := fun n => (successor (seq n)).choose_spec.choose
    extends' := fun n => (successor (seq n)).choose_spec.choose_spec }

namespace Ladder
variable (d : Ladder T)

abbrev M (n : ℕ) := (d.levels n).model
abbrev Domain := Σ n, (d.M n).Carrier

theorem bound (n : ℕ) : #(d.M n) ≤ #d.Domain :=
  mk_le_of_injective (@sigma_mk_injective ℕ (fun i => (d.M i).Carrier) n)

def into (n : ℕ) : ∀ m : ℕ, d.M n → d.M m
  | 0 => if h : n = 0 then fun a => h ▸ a else fun _ => Classical.choice inferInstance
  | m+1 => if h : n = m+1 then fun a => h ▸ a else d.step m ∘ into n m

@[simp] theorem into_self (n : ℕ) : d.into n n = id := by cases n <;> simp [into] <;> rfl

theorem into_succ {n m : ℕ} (h : n ≤ m) : d.into n (m+1) = d.step m ∘ d.into n m := by
  rw [into,dite_eq_right (by omega)]

theorem into_preserves {n m : ℕ} (h : n ≤ m) :
    Preserves L (id : d.M n → d.M n) (d.into n m) := by
  induction m, h using Nat.le_induction with
  | base => rw [into_self]; exact fun _ hp => hp
  | succ m hm ih =>
    rw [into_succ d hm]
    intro p hp
    have := (d.extends' m).preserves (p.relabel (d.into n m))
      (Formula.realize_relabel.mpr (ih p hp))
    rwa [Formula.realize_relabel] at this

theorem into_coherent {n m : ℕ} (h : n+1 ≤ m) (x : d.M n) :
    d.into (n+1) m (d.step n x) = d.into n m x := by
  induction m, h using Nat.le_induction with
  | base => rw [into_self,into_succ d le_rfl,into_self]; rfl
  | succ m hm ih =>
    rw [into_succ d hm,into_succ d (show n ≤ m by omega), Function.comp_apply,
      Function.comp_apply,ih]

def evalAt (m : ℕ) (x : d.Domain) : d.M m := d.into x.1 m x.2

abbrev Stable := {p : L.Formula d.Domain // ∃ n, ∀ m ≥ n, p.Realize (d.evalAt m)}

theorem finite_stable (ht : T.IsComplete) (s : Finset d.Stable) :
    ∃ x : d.Domain → d.M 0, ∀ p ∈ s, p.val.Realize x := by
  let stage : d.Stable → ℕ := fun p => p.property.choose
  let m := s.sup stage
  let p := Formula.iInf (fun i : s => i.val.val)
  have he : p.Realize (d.evalAt m) := Formula.realize_iInf.mpr fun i =>
    i.val.property.choose_spec m (Finset.le_sup (f := stage) i.property)
  obtain ⟨x,hx⟩ := transfer (equiv_of_complete ht (d.M m) (d.M 0)) p ⟨d.evalAt m,he⟩
  exact ⟨x,fun i hi => Formula.realize_iInf.mp hx ⟨i,hi⟩⟩

theorem common_target (ht : T.IsComplete) :
    ∃ N : Theory.ModelType.{u,u,u} T, #N = #d.Domain ∧
      ∃ f : ∀ n, d.M n → N, (∀ n, Preserves L (id : d.M n → d.M n) (f n)) ∧
      ∀ n x, f (n+1) (d.step n x) = f n x := by
  have : Infinite (d.M 0) := infinite_iff.mpr (d.levels 0).inf
  obtain ⟨N,hN,x,hx⟩ := realize_family (T := T) (d.M 0) _
    ((d.levels 0).inf.trans (d.bound 0))
    (lift_le.mpr ((d.levels 0).bound.trans (d.bound 0))) le_rfl
    (fun p : d.Stable => p.val) (d.finite_stable ht)
  refine ⟨N,hN,fun n a => x ⟨n,a⟩,?_,?_⟩
  · intro n p hp
    let j : d.M n → d.Domain := fun x => ⟨n,x⟩
    have st : ∀ m ≥ n, (p.relabel j).Realize (d.evalAt m) := fun m h =>
      Formula.realize_relabel.mpr (d.into_preserves h p hp)
    have h := hx ⟨p.relabel j,n,st⟩
    change (p.relabel j).Realize x at h
    rwa [Formula.realize_relabel] at h
  · intro n a
    let p : L.Formula d.Domain :=
      (var ⟨n+1,d.step n a⟩).equal (var ⟨n,a⟩)
    have st : ∀ m ≥ n+1, p.Realize (d.evalAt m) :=
      fun m h => Formula.realize_equal.mpr (d.into_coherent h a)
    exact Formula.realize_equal.mp (show p.Realize x from hx ⟨p,n+1,st⟩)

end Ladder
end LeastSpectrum.Limit

end

/-!
## Why a language bound matters

Enumerate a model by the disjoint union of the stages. A partial map is
extended one block at a time. Every finite tuple occurs by some stage,
which gives the elementary embedding into the common target. Thus any
fixed complete theory with infinite models has arbitrarily large
universal cardinals. At each of these cardinals there is a different
complete theory in the allowed language bound without a universal model.
-/
noncomputable section
namespace LeastSpectrum.Limit
open FirstOrder FirstOrder.Language Cardinal
universe u

variable {L : Language.{u,u}} {T : L.Theory}

namespace Ladder
variable (d : Ladder T)
def Prefix : ℕ → Type u
  | 0 => PEmpty
  | n+1 => Prefix n ⊕ (d.M n).Carrier

def inc : ∀ n : ℕ, d.Prefix n → d.Domain
  | 0 => fun x => PEmpty.elim x
  | n+1 => Sum.elim (inc n) (fun x => ⟨n,x⟩)

theorem included {m : ℕ} (a : d.Domain) (h : a.1 < m) : ∃ t, d.inc m t = a := by
  obtain ⟨n,a⟩ := a
  change n < m at h
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · subst m
      exact ⟨Sum.inr a,rfl⟩
    · obtain ⟨t,ht⟩ := ih e
      exact ⟨Sum.inl t,ht⟩

variable (B : Theory.ModelType.{u,u,u} T) (b : d.Domain → B)

abbrev Partial (n : ℕ) :=
  {y : d.Prefix n → d.M n // Preserves L (b ∘ d.inc n) y}

theorem first (ht : T.IsComplete) : Nonempty (d.Partial B b 0) := by
  let y : d.Prefix 0 → d.M 0 := fun x => PEmpty.elim x
  refine ⟨y,fun p hp => ?_⟩
  obtain ⟨z,hz⟩ := transfer (equiv_of_complete ht B (d.M 0)) p ⟨b ∘ d.inc 0,hp⟩
  have : z = y := funext (fun x => PEmpty.elim x)
  exact this ▸ hz

theorem advance (n : ℕ) (u : d.Partial B b n) :
    ∃ v : d.Partial B b (n+1), ∀ x : d.Prefix n, v.val (Sum.inl x) = d.step n (u.val x) := by
  let z : d.M n → B := fun a => b ⟨n,a⟩
  obtain ⟨t,ht⟩ := d.extends' n B (d.Prefix n) (b ∘ d.inc n) u.val u.property z
  have e : (b ∘ d.inc (n+1) : d.Prefix n ⊕ (d.M n).Carrier → B) =
      Sum.elim (b ∘ d.inc n) z := by
    funext x
    cases x <;> rfl
  refine ⟨⟨Sum.elim (d.step n ∘ u.val) t,?_⟩,fun _ => rfl⟩
  exact Eq.mpr (congrArg (fun x => Preserves L x (Sum.elim (d.step n ∘ u.val) t)) e) ht

theorem compatible (ht : T.IsComplete) :
    ∃ y : ∀ n, d.Prefix n → d.M n,
      (∀ n, Preserves L (b ∘ d.inc n) (y n)) ∧
      ∀ n (x : d.Prefix n), y (n+1) (Sum.inl x) = d.step n (y n x) := by
  let g : ∀ n, d.Partial B b n := Nat.rec (motive := d.Partial B b)
    (Classical.choice (d.first B b ht)) (fun n u => (d.advance B b n u).choose)
  exact ⟨fun n => (g n).val,fun n => (g n).property,fun n => (d.advance B b n (g n)).choose_spec⟩

theorem hosts (ht : T.IsComplete) :
    ∃ N : Theory.ModelType.{u,u,u} T, #N = #d.Domain ∧
      ∀ B : Theory.ModelType.{u,u,u} T, #B = #d.Domain → elem B N := by
  obtain ⟨N,hN,f,hf,comm⟩ := d.common_target ht
  refine ⟨N,hN,?_⟩
  intro M hM
  obtain ⟨e⟩ := Cardinal.eq.mp hM.symm
  obtain ⟨y,hy,cy⟩ := d.compatible M e ht
  let g : d.Domain → N := fun a => f (a.1+1) (y (a.1+1) (Sum.inr a.2))
  have hg (n : ℕ) (x : d.Prefix n) : g (d.inc n x) = f n (y n x) := by
    induction n with
    | zero => exact PEmpty.elim x
    | succ n ih =>
      change d.Prefix n ⊕ (d.M n).Carrier at x
      cases x with
      | inl a => rw [cy,comm]; exact ih a
      | inr a => rfl
  apply elementary_of_truth (g ∘ e.symm)
  intro k p x hp
  let level (i : Fin k) := (e.symm (x i)).1 + 1
  let n := Finset.univ.sup level
  have h (i : Fin k) : (e.symm (x i)).1 < n := Finset.le_sup (f := level) (Finset.mem_univ i)
  choose a ha using fun i => d.included _ (h i)
  have he : (e ∘ d.inc n) ∘ a = x := by
    funext i
    simp only [Function.comp_apply,ha,_root_.Equiv.apply_symm_apply]
  have hx : (p.relabel a).Realize (e ∘ d.inc n) := by rw [Formula.realize_relabel,he]; exact hp
  have h' := hy n _ hx
  have h'' := hf n ((p.relabel a).relabel (y n)) (Formula.realize_relabel.mpr h')
  rw [Formula.realize_relabel,Formula.realize_relabel] at h''
  have he' : (f n ∘ y n) ∘ a = (g ∘ e.symm) ∘ x := by
    funext i
    exact (hg n (a i)).symm.trans (congrArg g (ha i))
  rwa [he'] at h''
end Ladder

theorem arbitrarily_large (ht : T.IsComplete) (hi : ∃ M : Theory.ModelType.{u,u,u} T, Infinite M)
    (θ : Cardinal.{u}) : ∃ κ ≥ θ, κ ∈ spectrum T := by
  let k := max θ (max ℵ₀ L.card)
  have hk : ℵ₀ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hl : L.card ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨B,hB⟩ := Theory.exists_model_card_eq hi k hk (lift_le.mpr hl)
  let s : Stage T := ⟨B,hk.trans hB.symm.le,hl.trans hB.symm.le⟩
  let d := ladder s
  have hn : k ≤ #d.Domain := hB.symm.le.trans (d.bound 0)
  obtain ⟨N,hN,h⟩ := d.hosts ht
  exact ⟨#d.Domain,(le_max_left _ _).trans hn,hk.trans hn,
    (Sums.singleton_cover (hk.trans hn) (hl.trans hn) le_rfl ⟨N,hN⟩).mpr ⟨N,hN,h⟩⟩

theorem no_absolute_least (ht : T.IsComplete)
    (hi : ∃ M : Theory.ModelType.{u,u,u} T, Infinite M) (θ : Cardinal.{u}) :
    ∃ κ ≥ θ, κ ∈ spectrum T ∧ ∃ (K : Language.{u,u}) (S : K.Theory),
      K.card ≤ κ ∧ S.IsComplete ∧ (∃ M : Theory.ModelType.{u,u,u} S, Infinite M) ∧ κ ∉ spectrum S := by
  obtain ⟨κ,hθ,hκ⟩ := arbitrarily_large ht hi θ
  have hk := hκ.1
  refine ⟨κ,hθ,hκ,_,Bounded.universalTheory hk,Bounded.universal_card hk,
    Sums.sum_complete _,Bounded.universal_inf hk,?_⟩
  rintro ⟨_,h⟩
  have hh := Bounded.lower_power hk le_rfl le_rfl (cantor κ)
  exact (not_le_of_gt (cantor κ)) (hh.trans (h.le.trans (one_le_aleph0.trans hk)))
end LeastSpectrum.Limit

end

/-!
## Lemmas 2 and 3 in the interpreted-array formulation

The general statements below do not require a graph language. Each valid
representative designates a nonempty local structure and an injection
of it into the ambient domain. The test for each formula is stipulated
to express exactly (4). In the disjoint sum we construct these tests by
relativization and verify this stipulation.
-/
noncomputable section
namespace LeastSpectrum.Arrays
open Cardinal FirstOrder FirstOrder.Language Sums
universe u

variable {L K : Language.{u,u}} {M N B : Type u} {S : K.Theory} {n : ℕ}

structure Data (L : Language.{u,u}) (M : Type u) where
  active : Set M
  X : active → Type u
  [str : ∀ i, L.Structure (X i)]
  [ne : ∀ i, Nonempty (X i)]
  inc : ∀ i, X i → M
  inj : ∀ i, Function.Injective (inc i)
attribute [instance] Data.str Data.ne

def P (C : Data L M) (r : M) (p : L.Formula (Fin n)) (x : Fin n → M) :=
  ∃ (h : r ∈ C.active) (y : Fin n → C.X ⟨r,h⟩),
    C.inc ⟨r,h⟩ ∘ y = x ∧ p.Realize y

theorem extract (C : Data L M) (r : M) [L.Structure B] [Nonempty B] (f : B → M)
    (h : ∀ {n} (p : L.Formula (Fin n)) (x : Fin n → B), p.Realize x → P C r p (f ∘ x)) :
    ∃ (hr : r ∈ C.active) (e : B ↪ₑ[L] C.X ⟨r,hr⟩), C.inc ⟨r,hr⟩ ∘ e = f := by
  have each (b : B) : ∃ (hr : r ∈ C.active) (v : C.X ⟨r,hr⟩), C.inc ⟨r,hr⟩ v = f b := by
    obtain ⟨hr,y,e,_⟩ := h (⊤ : L.Formula (Fin 1)) (fun _ => b) (Formula.realize_top.mpr trivial)
    exact ⟨hr,y 0,congrFun e 0⟩
  obtain ⟨hr,_,_⟩ := each (Classical.choice inferInstance)
  let i : C.active := ⟨r,hr⟩
  have pre (b : B) : ∃ v : C.X i, C.inc i v = f b := by
    obtain ⟨_,x,hx⟩ := each b
    exact ⟨x,hx⟩
  choose g hg using pre
  have truth {n} (p : L.Formula (Fin n)) (x : Fin n → B) (hp : p.Realize x) :
      p.Realize (g ∘ x) := by
    obtain ⟨_,y,e,hy⟩ := h p x hp
    have eq : g ∘ x = y := funext fun k => C.inj i ((hg _).trans (congrFun e k).symm)
    rwa [eq]
  refine ⟨hr,⟨g,fun {n} p x => ⟨?_,truth p x⟩⟩,funext hg⟩
  intro hp
  by_contra hn
  exact Formula.realize_not.mp (truth p.not x (Formula.realize_not.mpr hn)) hp

/-- Lemma 3. Inequalities and all negated formulas are among the tests,
so the restriction is already injective and elementary. -/
theorem lemma3 (C : Data L M) (D : Data L N) (f : M → N)
    (h : ∀ r {n} (p : L.Formula (Fin n)) (x : Fin n → M),
      P C r p x → P D (f r) p (f ∘ x)) (i : C.active) :
    ∃ (hr : f i.val ∈ D.active) (e : C.X i ↪ₑ[L] D.X ⟨f i.val,hr⟩),
      D.inc ⟨f i.val,hr⟩ ∘ e = f ∘ C.inc i := by
  apply extract
  intro n p x hp
  exact h i.val p (C.inc i ∘ x) ⟨i.property,x,rfl,hp⟩

/-- A separate definable test for each local formula, uniform over the
models of the ambient theory. -/
structure Interpretation (L : Language.{u,u}) (S : K.Theory) where
  data : ∀ M : Theory.ModelType.{u,u,u} S, Data L M
  test : ∀ {n}, L.Formula (Fin n) → K.Formula (Option (Fin n))
  correct : ∀ (M : Theory.ModelType.{u,u,u} S) {n} (p : L.Formula (Fin n)) (r : M)
    (x : Fin n → M), (test p).Realize (arg r x) ↔ P (data M) r p x

def Ample (I : Interpretation L S) (D : Theory.ModelType.{u,u,u} S) :=
  ∀ p : L.Sentence, Possible L.infiniteTheory p → ∃ i, (I.data D).X i ⊨ p

theorem Ample.infinite {I : Interpretation L S} {D : Theory.ModelType.{u,u,u} S}
    (hd : Ample I D) : Infinite D := by
  apply infinite_iff.mpr
  apply aleph0_le.mpr
  intro n
  let _ := Language.Inhabited.trivialStructure L (α := ULift.{u} ℕ)
  have ho : Possible L.infiniteTheory (Sentence.cardGe L n) :=
    ⟨Theory.ModelType.of _ (ULift.{u} ℕ),(Sentence.realize_cardGe _ _).mpr
      (natCast_le_aleph0.trans (aleph0_le_mk (ULift.{u} ℕ)))⟩
  obtain ⟨i,hi⟩ := hd _ ho
  exact ((Sentence.realize_cardGe _ _).mp hi).trans (mk_le_of_injective ((I.data D).inj i))

/-- Lemma 2. Only the single-class density condition (3) is used. -/
theorem lemma2 (I : Interpretation L S) (D : Theory.ModelType.{u,u,u} S)
    (hd : Ample I D) (B : Type u) [L.Structure B] [Infinite B] (hl : K.card ≤ #B) :
    ∃ M : Theory.ModelType.{u,u,u} S, #M = #B ∧
      ∃ i, Nonempty (B ↪ₑ[L] (I.data M).X i) := by
  classical
  have : Infinite D := hd.infinite
  let J := {a : Fact L B // a.form.Realize id}
  let query := fun a : J => (I.test a.val.p).relabel (Option.map a.val.x)
  have finite (s : Finset J) : ∃ v : Option B → D, ∀ a ∈ s, (query a).Realize v := by
    let d := Formula.iInf (fun a : s => a.val.val.form)
    have h : Possible L.infiniteTheory d.exClosure :=
      ⟨Theory.ModelType.of _ B,(close_iff d).mpr
        ⟨id,Formula.realize_iInf.mpr fun a => a.val.property⟩⟩
    obtain ⟨i,hi⟩ := hd _ h
    obtain ⟨x,hx⟩ := (close_iff d).mp hi
    let v := arg i.val ((I.data D).inc i ∘ x)
    refine ⟨v,fun a ha => ?_⟩
    have e : v ∘ Option.map a.val.x = arg i.val ((I.data D).inc i ∘ (x ∘ a.val.x)) := by
      funext j
      cases j <;> rfl
    unfold query
    rw [Formula.realize_relabel,e,I.correct]
    exact ⟨i.property,x ∘ a.val.x,rfl,Formula.realize_relabel.mp (Formula.realize_iInf.mp hx ⟨a,ha⟩)⟩
  have hB := aleph0_le_mk B
  have hc : #(Option B) ≤ #B := by
    rw [mk_option]
    exact add_le_of_le hB le_rfl (one_le_aleph0.trans hB)
  obtain ⟨M,hM,v,hv⟩ := realize_family (T := S) D _ hB (lift_le.mpr hl) hc query finite
  have truth {n} (p : L.Formula (Fin n)) (x : Fin n → B) (hp : p.Realize x) :
      P (I.data M) (v none) p ((v ∘ some) ∘ x) := by
    have h := hv ⟨⟨n,p,x⟩,Formula.realize_relabel.mpr hp⟩
    change ((I.test p).relabel (Option.map x)).Realize v at h
    have e : v ∘ Option.map x = arg (v none) ((v ∘ some) ∘ x) := by
      funext j
      cases j <;> rfl
    rwa [Formula.realize_relabel,e,I.correct] at h
  obtain ⟨hi,e,_⟩ := extract _ _ _ @truth
  exact ⟨M,hM,⟨_,hi⟩,⟨e⟩⟩

/-- Implementation of (4) for a disjoint sum. -/
def ofChart [(Plus L).Structure M] (C : Chart L M) : Data L M where
  active := Set.univ
  X i := C.X (C.idx i.val)
  inc i := C.inc (C.idx i.val)
  inj i := C.inj (C.idx i.val)

variable [L.IsRelational]
def guarded (p : L.Formula (Fin n)) : (Plus L).Formula (Option (Fin n)) :=
  (restrictF p) ⊓ Formula.iInf (fun i : Fin n =>
    (E L).formula₂ (var none) (var (some i)))

theorem guarded_iff [(Plus L).Structure M] (C : Chart L M) (p : L.Formula (Fin n))
    (r : M) (x : Fin n → M) : (guarded p).Realize (arg r x) ↔ P (ofChart C) r p x := by
  simp only [guarded,Formula.realize_inf,Formula.realize_iInf,Formula.realize_rel₂,
    Term.realize_var]
  constructor
  · rintro ⟨h,hh⟩
    choose y hy using fun i => C.onto (C.idx r) (x i) ((C.eqv _ _).mp (hh i)).symm
    have e : C.inc (C.idx r) ∘ y = x := funext hy
    refine ⟨Set.mem_univ _,y,e,?_⟩
    exact (restrict_formula C (r := r) rfl p y).mp (by rwa [e])
  · rintro ⟨hr,y,rfl,h⟩
    refine ⟨(restrict_formula C (r := r) rfl p y).mpr h,fun i => ?_⟩
    exact (C.eqv _ _).mpr (C.index _ _).symm

def interpretation {S : (Plus L).Theory} (C : ∀ M : Theory.ModelType.{u,u,u} S, Chart L M) :
    Interpretation L S where
  data M := ofChart (C M)
  test := guarded
  correct M := guarded_iff (C M)

theorem ample_of_dense {S : (Plus L).Theory} (C : ∀ M : Theory.ModelType.{u,u,u} S, Chart L M)
    (D : Theory.ModelType.{u,u,u} S) (h : Dense L.infiniteTheory (C D)) :
    Ample (interpretation C) D := by
  intro p hp
  obtain ⟨i,_,hi⟩ := h.fresh p hp ∅
  refine ⟨⟨(C D).rep i,Set.mem_univ _⟩,?_⟩
  exact Eq.mpr (congrArg (fun j => (C D).X j ⊨ p) ((C D).idx_rep i)) hi
end LeastSpectrum.Arrays

end

/-!
## The joint embedding variant from Section 3

For ordinary embeddings no completeness hypothesis is needed. A finite
set of requests concerns finitely many source structures, which the
joint embedding property places in one model. Compactness then realizes
the full collection with precisely the prescribed size.
-/
noncomputable section
namespace LeastSpectrum.Arrays
open Cardinal FirstOrder FirstOrder.Language FirstOrder.Language.Structure Sums
universe u

variable {L K : Language.{u,u}} {T : L.Theory} {S : K.Theory}
  {X Y : Type u} {κ μ : Cardinal.{u}}

universe v w

def ordinary {K : Language.{v,w}} {A : K.Theory}
    (B N : Theory.ModelType.{v,w,u} A) := Nonempty (B ↪[K] N)

def JEP {A : Language.{v,w}} (T : A.Theory) : Prop :=
  ∀ B M : Theory.ModelType.{v,w,u} T, ∃ N : Theory.ModelType.{v,w,u} T,
    ordinary B N ∧ ordinary M N

abbrev Diagram (L : Language.{u,u}) (X : Type u) [L.Structure X] :=
  {p : L.Formula X // ∀ (M : Type u) [L.Structure M] (e : X ↪[L] M), p.Realize e}

/-- The diagram includes inequalities, function graphs and both signs
of every atomic relation. These suffice for an ordinary embedding. -/
theorem of_diagram [L.Structure X] [L.Structure Y] (f : X → Y)
    (h : ∀ p : Diagram L X, p.val.Realize f) : Nonempty (X ↪[L] Y) := by
  refine ⟨{ toFun := f, inj' := ?_, map_fun' := ?_, map_rel' := ?_ }⟩
  · intro x y he
    by_contra hn
    let p : L.Formula X := ((var x).equal (var y)).not
    have d : ∀ (M : Type u) [L.Structure M] (e : X ↪[L] M), p.Realize e := by
      intro M _ e
      exact Formula.realize_not.mpr (fun ha => e.injective.ne hn (Formula.realize_equal.mp ha))
    exact Formula.realize_not.mp (show p.Realize f from h ⟨p,d⟩) (Formula.realize_equal.mpr he)
  · intro n g x
    let p : L.Formula X := (Formula.graph g).relabel (Fin.cons (funMap g x) x)
    have d : ∀ (M : Type u) [L.Structure M] (e : X ↪[L] M), p.Realize e := by
      intro M _ e
      unfold p
      rw [Formula.realize_relabel,Fin.comp_cons,Formula.realize_graph]
      exact (e.map_fun _ _).symm
    have hp : p.Realize f := h ⟨p,d⟩
    unfold p at hp
    rw [Formula.realize_relabel,Fin.comp_cons,Formula.realize_graph] at hp
    exact hp.symm
  · intro n R x
    let p : L.Formula X := R.formula (var ∘ x)
    have eq (M : Type u) [L.Structure M] (e : X ↪[L] M) :
        p.Realize e ↔ RelMap R x := (Formula.realize_rel).trans (e.map_rel _ _)
    change RelMap R (f ∘ x) ↔ _
    rw [← show p.Realize f ↔ RelMap R (f ∘ x) from Formula.realize_rel]
    constructor
    · intro hp
      by_contra hn
      have neg : p.not.Realize f := h ⟨p.not,fun M _ e =>
        Formula.realize_not.mpr (fun ht => hn ((eq M e).mp ht))⟩
      exact Formula.realize_not.mp neg hp
    · intro hr
      exact h ⟨p,fun M _ e => (eq M e).mpr hr⟩

theorem finite_joint (ht : JEP.{u} T)
    (hi : ∃ M : Theory.ModelType.{u,u,u} T, Infinite M)
    {I : Type u} (F : Family T I) (s : Finset I) :
    ∃ M : Theory.ModelType.{u,u,u} T, Infinite M ∧ ∀ i ∈ s, ordinary (F i) M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨M,hM⟩ := hi
    exact ⟨M,hM,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨M,hM,h⟩ := ih
    obtain ⟨N,e,⟨d⟩⟩ := ht (F i) M
    refine ⟨N,Infinite.of_injective d d.injective,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hs
    · exact e
    · exact ⟨d.comp (h j hs).some⟩

theorem ordinary_joint (ht : JEP.{u} T)
    (hi : ∃ M : Theory.ModelType.{u,u,u} T, Infinite M)
    (hk : ℵ₀ ≤ κ) (hl : L.card ≤ κ) {I : Type u} (F : Family T I)
    (hc : #I ≤ κ) (hf : ∀ i, #(F i) ≤ κ) :
    ∃ N : Theory.ModelType.{u,u,u} T, #N = κ ∧ ∀ i, ordinary (F i) N := by
  classical
  let J := Σ i, Diagram L (F i)
  let p : J → L.Formula (Total F) := fun j => j.2.val.relabel (fun x => ⟨j.1,x⟩)
  have finite (s : Finset J) : ∃ M : Theory.ModelType.{u,u,u} T, Infinite M ∧
      ∃ v : Total F → M, ∀ a ∈ s, (p a).Realize v := by
    let t := s.image Sigma.fst
    obtain ⟨M,hM,h⟩ := finite_joint ht hi F t
    let v : Total F → M := fun a =>
      if e : a.1 ∈ t then (h a.1 e).some a.2 else Classical.choice inferInstance
    refine ⟨M,hM,v,?_⟩
    rintro ⟨i,q⟩ hq
    have e : i ∈ t := Finset.mem_image_of_mem Sigma.fst hq
    have eq : v ∘ (fun x : F i => (⟨i,x⟩ : Total F)) = (h i e).some := by
      funext x
      simp only [v,Function.comp_apply,dite_eq_left e]
    unfold p
    rw [Formula.realize_relabel]
    exact Eq.mpr (congrArg (fun z => q.val.Realize z) eq) (q.property M (h i e).some)
  obtain ⟨N,hn,v,hv⟩ := realize_varying (T := T) κ hk (lift_le.mpr hl)
    (sigma_bound hk hc hf) p finite
  refine ⟨N,hn,fun i => of_diagram (fun x : F i => v ⟨i,x⟩) ?_⟩
  intro q
  exact Formula.realize_relabel.mp (show (q.val.relabel (fun x => (⟨i,x⟩ : Total F))).Realize v
    from hv ⟨i,q⟩)

def Sends (I : Interpretation L S) (B H : Theory.ModelType.{u,u,u} S) :=
  ∃ f : B → H, ∀ r {n} (p : L.Formula (Fin n)) (x : Fin n → B),
    P (I.data B) r p x → P (I.data H) (f r) p (f ∘ x)

theorem ordinary_host (ht : JEP.{u} T) (hi : ∃ M : Theory.ModelType.{u,u,u} T, Infinite M)
    (hm : ℵ₀ ≤ μ) (hl : L.card ≤ μ) (I : Interpretation L S)
    (H : Theory.ModelType.{u,u,u} S) (hH : #H = μ) :
    ∃ J : Theory.ModelType.{u,u,u} T, #J = μ ∧ ∀ i, (I.data H).X i ⊨ T →
      Nonempty ((I.data H).X i ↪[L] J) := by
  let C := I.data H
  let Y := {i : C.active // C.X i ⊨ T}
  let F : Family T Y := fun i => i.property.bundled
  have b : #Y ≤ μ := (mk_subtype_le _).trans ((mk_subtype_le _).trans hH.le)
  have bf : ∀ i, #(F i) ≤ μ := fun i => (mk_le_of_injective (C.inj i.val)).trans hH.le
  obtain ⟨J,hJ,h⟩ := ordinary_joint ht hi hm hl F b bf
  exact ⟨J,hJ,fun i he => h ⟨i,he⟩⟩

/-- The incomplete-theory version of (5) preserves the index type
and both model sizes. -/
theorem joint_embedding_variant (ht : JEP.{u} T)
    (hi : ∃ M : Theory.ModelType.{u,u,u} T, Infinite M)
    (I : Interpretation L S) (D : Theory.ModelType.{u,u,u} S) (hd : Ample I D)
    (hk : ℵ₀ ≤ κ) (hm : κ ≤ μ) (hl : L.card ≤ μ) (hs : K.card ≤ κ)
    {Z : Type u} (cover : Covers S κ μ (Sends I) Z) :
    Covers T κ μ ordinary Z := by
  obtain ⟨H,hH,h⟩ := cover
  choose J hJ d using fun i => ordinary_host ht hi (hk.trans hm) hl I (H i) (hH i)
  refine ⟨J,hJ,?_⟩
  intro B hB
  have : Infinite B := infinite_iff.mpr (hk.trans hB.symm.le)
  obtain ⟨M,hM,i,⟨e⟩⟩ := lemma2 I D hd B (hs.trans hB.symm.le)
  obtain ⟨j,f,hf⟩ := h M (hM.trans hB)
  obtain ⟨r,g,_⟩ := lemma3 _ _ f hf i
  have hmt := ((g.comp e).theory_model_iff T).mp B.is_model
  obtain ⟨k⟩ := d j ⟨_,r⟩ hmt
  exact ⟨j,⟨k.comp (g.comp e).toEmbedding⟩⟩
end LeastSpectrum.Arrays

end

/-!# Transferring a family of hosts through interpreted classes

For a fixed host we combine all its designated models of the target
theory. The language can have functions and the representatives may
designate overlapping subsets of the host.
-/
noncomputable section
namespace LeastSpectrum.Arrays
open Cardinal FirstOrder FirstOrder.Language Sums
universe u

variable {L K : Language.{u,u}} {T : L.Theory} {S : K.Theory}
  {κ μ : Cardinal.{u}}

theorem elementary_sends (I : Interpretation L S) (B H : Theory.ModelType.{u,u,u} S)
    (h : elem B H) : Sends I B H := by
  obtain ⟨e⟩ := h
  refine ⟨e,?_⟩
  intro r n p x hx
  have he : e ∘ arg r x = arg (e r) (e ∘ x) := by
    funext j
    cases j <;> rfl
  have hp := (e.map_formula (I.test p) (arg r x)).mpr ((I.correct B p r x).mpr hx)
  rw [he] at hp
  exact (I.correct H p _ _).mp hp

/-- All eligible classes in one ambient host share one elementary target.
We use the full theory of a model so that the axioms of infinity are
literally included, even if the given complete theory is not deductively closed. -/
theorem elementary_host (ht : T.IsComplete)
    (hi : ∃ M : Theory.ModelType.{u,u,u} T, Infinite M)
    (hm : ℵ₀ ≤ μ) (hl : L.card ≤ μ) (I : Interpretation L S)
    (H : Theory.ModelType.{u,u,u} S) (hH : #H = μ) :
    ∃ J : Theory.ModelType.{u,u,u} T, #J = μ ∧ ∀ i, (I.data H).X i ⊨ T →
      Nonempty ((I.data H).X i ↪ₑ[L] J) := by
  obtain ⟨M,hM⟩ := hi
  let C := I.data H
  let Y := {i : C.active // C.X i ⊨ T}
  have b : #Y ≤ μ := (mk_subtype_le _).trans ((mk_subtype_le _).trans hH.le)
  have bf : ∀ i : Y, #(C.X i.val) ≤ μ :=
    fun i => (mk_le_of_injective (C.inj i.val)).trans hH.le
  have hin : L.infiniteTheory ⊆ L.completeTheory M :=
    Theory.model_iff_subset_completeTheory.mp (inferInstance : M ⊨ L.infiniteTheory)
  have each (i : Y) : C.X i.val ⊨ L.completeTheory M := by
    have := i.property
    exact (equiv_of_complete ht (C.X i.val) M).theory_model_iff.mpr model_completeTheory
  obtain ⟨N,hN⟩ := joint (completeTheory.isComplete L M) hin hm hl
    (fun i : Y => C.X i.val) each b bf
  have : N.obj ⊨ T := N.obj.is_model.mono (Theory.model_iff_subset_completeTheory.mp M.is_model)
  exact ⟨Theory.ModelType.of T N.obj,N.size,fun i he => hN ⟨i,he⟩⟩

/-- The family reduction of Section 3, for any maps preserving the tests. -/
theorem class_reduction (ht : T.IsComplete)
    (hi : ∃ M : Theory.ModelType.{u,u,u} T, Infinite M)
    (I : Interpretation L S) (D : Theory.ModelType.{u,u,u} S) (hd : Ample I D)
    (hk : ℵ₀ ≤ κ) (hm : κ ≤ μ) (hl : L.card ≤ μ) (hs : K.card ≤ κ)
    {Z : Type u} (cover : Covers S κ μ (Sends I) Z) :
    Covers T κ μ elem Z := by
  obtain ⟨H,hH,h⟩ := cover
  choose J hJ d using fun i => elementary_host ht hi (hk.trans hm) hl I (H i) (hH i)
  refine ⟨J,hJ,?_⟩
  intro B hB
  have : Infinite B := infinite_iff.mpr (hk.trans hB.symm.le)
  obtain ⟨M,hM,i,⟨e⟩⟩ := lemma2 I D hd B (hs.trans hB.symm.le)
  obtain ⟨j,f,hf⟩ := h M (hM.trans hB)
  obtain ⟨r,g,_⟩ := lemma3 _ _ f hf i
  have hmt := ((g.comp e).theory_model_iff T).mp B.is_model
  obtain ⟨k⟩ := d j ⟨_,r⟩ hmt
  exact ⟨j,⟨k.comp (g.comp e)⟩⟩

end LeastSpectrum.Arrays

end

/-!# Quantifier elimination in the relational presentation

A formula on a nonempty variable list is equivalent to an atomic formula.
For the empty list, completeness selects one of the two truth constants.
-/
noncomputable section
namespace LeastSpectrum.Bounded
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u v w z s
variable {k : Cardinal.{u}} {L : Language.{v,w}}

/-- Every formula on a finite variable list has a quantifier-free
equivalent on that very list, including when it is empty. -/
def Eliminates (T : L.Theory) : Prop :=
  ∀ (n : ℕ) (p : L.Formula (Fin n)), ∃ q : L.Formula (Fin n), q.IsQF ∧ (p ⇔[T] q)

theorem quantifier_elimination (c : Codes L k) (M : Type z) [L.Structure M] [Nonempty M] :
    Eliminates (codedTheory c M) := by
  let _ := expansion c M
  intro n p
  cases n with
  | zero =>
    have same (H : Theory.ModelType.{u,u,u} (codedTheory c M)) (x : Fin 0 → H) :
        p.Realize x ↔ p.Realize (default : Fin 0 → M) := by
      have e : H ≅[Big k] M := elementarilyEquivalent_iff.mpr (realize_iff_of_model_completeTheory M H)
      constructor
      · intro hp
        obtain ⟨y,hy⟩ := transfer e p ⟨x,hp⟩
        rwa [Subsingleton.elim y default] at hy
      · intro hp
        obtain ⟨y,hy⟩ := transfer e.symm p ⟨default,hp⟩
        rwa [Subsingleton.elim y x] at hy
    by_cases h : p.Realize (default : Fin 0 → M)
    · refine ⟨⊤,BoundedFormula.IsQF.top,?_⟩
      intro H x y
      rw [Subsingleton.elim y default,BoundedFormula.realize_iff]
      exact Iff.intro (fun _ => Formula.realize_top.mpr trivial) (fun _ => (same H x).mpr h)
    · refine ⟨⊥,BoundedFormula.isQF_bot,?_⟩
      intro H x y
      rw [Subsingleton.elim y default,BoundedFormula.realize_iff]
      exact Iff.intro (fun hp => (h ((same H x).mp hp)).elim) (fun hf => (Formula.realize_bot.mp hf).elim)
  | succ n =>
    let t : Fin (n+2) → Fin (n+1) := Fin.cons 0 id
    let r := sym c (translated c p)
    refine ⟨r.formula (var ∘ t),r.isQF _,?_⟩
    intro H x y
    rw [Subsingleton.elim y default,BoundedFormula.realize_iff]
    change p.Realize x ↔ (r.formula (var ∘ t)).Realize x
    rw [Formula.realize_rel]
    have e : x ∘ t = Fin.cons (x 0) x := Fin.comp_cons x 0 id
    change p.Realize x ↔ RelMap r (x ∘ t)
    rw [e]
    exact atom_models c M p x (x 0)

end LeastSpectrum.Bounded

end

/-!# Consequences of the class construction and relational coding
-/
noncomputable section
namespace LeastSpectrum.Bounded
open FirstOrder FirstOrder.Language Cardinal Sums Arrays
universe u v w

/-- The sum with no local restrictions beyond infinity transfers entire
families, preserving the index type, to any theory in the language bound. -/
theorem sum_reduction {k κ μ : Cardinal.{u}} (hk : ℵ₀ ≤ k) (hl : k ≤ κ) (hm : κ ≤ μ)
    {L : Language.{v,w}} {T : L.Theory} (hc : lift.{u} L.card ≤ lift.{max v w} k)
    (ht : T.IsComplete) (hi : ∃ M : Theory.ModelType.{v,w,max v w} T, Infinite M)
    {Z : Type u} (cover : Covers (universalTheory hk) κ μ elem Z) :
    Covers T κ μ elem Z := by
  obtain ⟨M,hM⟩ := hi
  obtain ⟨c⟩ := codes_exist hk hc
  let a := setup hk
  let D := bundle a (Profile.blank _ k) (big_card hk).le
  choose C hC using fun H : Theory.ModelType.{u,u,u} (universalTheory hk) => has_chart a H
  have hd := ample_of_dense C D (hC D)
  have hc' : (Big k).card ≤ κ := (big_card hk).le.trans hl
  obtain ⟨B,hB⟩ := point_model a hc' (point c M)
  have binf : Infinite B := infinite_iff.mpr ((hk.trans hl).trans hB.symm.le)
  apply converts c M ht (hc.trans (lift_le.mpr (hl.trans hm)))
  exact class_reduction (point c M).property.2.isComplete ⟨B,binf⟩
    (interpretation C) D hd (hk.trans hl) hm (hc'.trans hm) ((universal_card hk).trans hl)
    (cover.weaken (elementary_sends _))

/-- The relational presentation of a least-spectrum graph has quantifier
elimination and the same universality numbers at every infinite pair.
Every ordinary embedding of its models is elementary. -/
theorem relational_witness :
    ∃ (L : Language.{0,0}) (T : L.Theory), L.IsRelational ∧ Eligible T ∧ Eliminates T ∧
      (∀ B H : Theory.ModelType.{0,0,u} T, ∀ e : B ↪[L] H,
        ∃ f : B ↪ₑ[L] H, (f : B → H) = e) ∧
      (∀ κ μ : Cardinal.{u}, ℵ₀ ≤ κ → κ ≤ μ →
        univ T κ μ = univ (graphTheory 3) κ μ) ∧
      spectrum.{u} T = commonSpectrum := by
  let k := (ℵ₀ : Cardinal.{0})
  have hk : ℵ₀ ≤ k := le_rfl
  obtain ⟨c⟩ := codes_exist hk (count_bound Language.graph hk)
  let a := witness 3
  let _ := a.code.G.structure
  have : Infinite a.code.V := a.infinite
  have : a.code.V ⊨ graphTheory 3 := model_completeTheory
  let T := codedTheory c a.code.V
  have ht : Eligible T := by
    let _ := expansion c a.code.V
    have : a.code.V ⊨ T := model_completeTheory
    exact ⟨mk_le_aleph0_iff.mp (big_card hk).le,completeTheory.isComplete _ _,
      Theory.ModelType.of T a.code.V,a.infinite⟩
  have eq (κ μ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hμ : κ ≤ μ) :
      univ T κ μ = univ (graphTheory 3) κ μ := by
    refine le_antisymm (maximal a ht hκ hμ) ?_
    obtain ⟨I,hI,H⟩ := size_attained ht hκ hμ
    exact csInf_le' ⟨I,hI,converts c a.code.V a.complete (count_bound _ (hκ.trans hμ)) H⟩
  refine ⟨Big k,T,inferInstance,ht,quantifier_elimination c a.code.V,
    elementary_of_embedding c a.code.V,eq,?_⟩
  have hspec : spectrum.{u} (graphTheory 3) = commonSpectrum := (graph_spec 3).2.2.2
  rw [← hspec]
  ext κ
  exact ⟨fun h => ⟨h.1,(eq κ κ h.1 le_rfl).symm.trans h.2⟩,
    fun h => ⟨h.1,(eq κ κ h.1 le_rfl).trans h.2⟩⟩

end LeastSpectrum.Bounded

end

/-!## Ordinary embeddings and amalgamation

Two complete diagrams can be realized together when their common
parameters agree on all formulas. Empty parameter lists give joint
embedding. Elementary images of a common model give amalgamation.
-/
noncomputable section
namespace LeastSpectrum.Arrays
open Cardinal FirstOrder FirstOrder.Language Limit Bounded
universe u

variable {L : Language.{0,0}} {T : L.Theory} {X Y : Type u}

/-- Preservation of the elementary diagram by a specified map. -/
def diagramEmbedding [L.Structure X] [L.Structure Y] (f : X → Y)
    (h : ∀ p : L.Formula X, p.Realize id → p.Realize f) : X ↪ₑ[L] Y := by
  refine ⟨f,?_⟩
  intro n p x
  have move (q : L.Formula (Fin n)) (hq : q.Realize x) : q.Realize (f ∘ x) :=
    Formula.realize_relabel.mp (h (q.relabel x) (Formula.realize_relabel.mpr hq))
  refine ⟨?_,move p⟩
  intro hp
  by_contra hn
  exact Formula.realize_not.mp (move p.not (Formula.realize_not.mpr hn)) hp

theorem glue (ht : Eligible T) (B N : Theory.ModelType.{0,0,u} T) (x : X → B) (y : X → N)
    (agree : ∀ p : L.Formula X, p.Realize y → p.Realize x) :
    ∃ (J : Theory.ModelType.{0,0,u} T) (i : B ↪ₑ[L] J) (j : N ↪ₑ[L] J),
      ∀ a, i (x a) = j (y a) := by
  classical
  obtain ⟨hc,ht,M,hM⟩ := ht
  have : Infinite B := (equiv_of_complete ht M B).infinite_iff.mp hM
  let W := B ⊕ N
  let I := {p : L.Formula B // p.Realize id} ×
    {q : L.Formula (X ⊕ N) // q.Realize (Sum.elim y id)}
  let req := fun a : I =>
    (a.1.val.relabel (Sum.inl : B → W)) ⊓ (a.2.val.relabel (Sum.map x id))
  have fin (s : Finset I) : ∃ v : W → B, ∀ a ∈ s, (req a).Realize v := by
    let d := Formula.iInf (fun a : s => a.val.2.val)
    have hd : (closeRight d).Realize y :=
      (closeRight_iff d y).mpr ⟨id,Formula.realize_iInf.mpr fun a => a.val.2.property⟩
    obtain ⟨z,hz⟩ := (closeRight_iff d x).mp (agree _ hd)
    let v : W → B := Sum.elim id z
    have e : v ∘ Sum.map x id = Sum.elim x z := by funext a; cases a <;> rfl
    refine ⟨v,fun a ha => Formula.realize_inf.mpr
      ⟨Formula.realize_relabel.mpr a.1.property,Formula.realize_relabel.mpr ?_⟩⟩
    rw [e]
    exact Formula.realize_iInf.mp hz ⟨a,ha⟩
  have : Infinite W := Infinite.of_injective (Sum.inl : B → W) Sum.inl_injective
  obtain ⟨J,_,v,hv⟩ := realize_family (T := T) B (#W) (aleph0_le_mk W)
    (count_bound _ (aleph0_le_mk W)) le_rfl req fin
  have left (p : L.Formula B) (hp : p.Realize id) : p.Realize (v ∘ Sum.inl) :=
    Formula.realize_relabel.mp (Formula.realize_inf.mp
      (hv (⟨p,hp⟩,⟨⊤,Formula.realize_top.mpr trivial⟩))).1
  have right (q : L.Formula (X ⊕ N)) (hq : q.Realize (Sum.elim y id)) :
      q.Realize (v ∘ Sum.map x id) :=
    Formula.realize_relabel.mp (Formula.realize_inf.mp
      (hv (⟨⊤,Formula.realize_top.mpr trivial⟩,⟨q,hq⟩))).2
  have tail (q : L.Formula N) (hq : q.Realize id) : q.Realize (v ∘ Sum.inr) := by
    have h := Formula.realize_relabel.mp (right (q.relabel Sum.inr) (Formula.realize_relabel.mpr hq))
    exact h
  refine ⟨J,diagramEmbedding _ left,diagramEmbedding _ tail,fun a => ?_⟩
  exact Formula.realize_equal.mp
    (right ((var (.inl a)).equal (var (.inr (y a)))) (Formula.realize_equal.mpr rfl))

def Amalgamates (T : L.Theory) : Prop :=
  ∀ (A B N : Theory.ModelType.{0,0,u} T) (e : A ↪[L] B) (f : A ↪[L] N),
    ∃ (J : Theory.ModelType.{0,0,u} T) (i : B ↪[L] J) (j : N ↪[L] J),
      ∀ a, i (e a) = j (f a)

theorem joint_embedding (ht : Eligible T) : JEP.{u} T := by
  intro B N
  let x : PEmpty.{u+1} → B := PEmpty.elim
  let y : PEmpty.{u+1} → N := PEmpty.elim
  have agree (p : L.Formula PEmpty.{u+1}) (hp : p.Realize y) : p.Realize x := by
    obtain ⟨z,hz⟩ := transfer (equiv_of_complete ht.2.1 N B) p ⟨y,hp⟩
    rwa [Subsingleton.elim z x] at hz
  obtain ⟨J,i,j,_⟩ := glue ht B N x y agree
  exact ⟨J,⟨i.toEmbedding⟩,⟨j.toEmbedding⟩⟩

theorem amalgamation (ht : Eligible T)
    (he : ∀ B H : Theory.ModelType.{0,0,u} T, ∀ e : B ↪[L] H,
      ∃ f : B ↪ₑ[L] H, (f : B → H) = e) : Amalgamates.{u} T := by
  intro A B N e f
  obtain ⟨e',he'⟩ := he A B e
  obtain ⟨f',hf'⟩ := he A N f
  have agree (p : L.Formula A) (hp : p.Realize f') : p.Realize e' :=
    (e'.map_formula p id).mpr ((f'.map_formula p id).mp hp)
  obtain ⟨J,i,j,h⟩ := glue ht B N e' f' agree
  rw [he',hf'] at h
  exact ⟨J,i.toEmbedding,j.toEmbedding,h⟩
end LeastSpectrum.Arrays

end

/-!## A relational witness for ordinary embeddings

The relational witness has quantifier elimination, joint embedding
and amalgamation. Its ordinary and elementary universality numbers
coincide and are the pointwise maximum for ordinary embeddings.
-/
noncomputable section
namespace LeastSpectrum
open FirstOrder FirstOrder.Language Cardinal Bounded Arrays
universe u

def ordinaryValues (κ μ : Cardinal.{u}) : Set Cardinal.{u} :=
  {χ | ∃ (L : Language.{0,0}) (T : L.Theory), Eligible T ∧ number T κ μ ordinary = χ}

theorem ordinary_comparison :
    ∃ (L : Language.{0,0}) (T : L.Theory),
      L.IsRelational ∧ Eligible T ∧ Eliminates T ∧ JEP.{u} T ∧ Amalgamates.{u} T ∧
      (∀ κ μ : Cardinal.{u}, ℵ₀ ≤ κ → κ ≤ μ →
        number T κ μ ordinary = univ T κ μ ∧
        IsGreatest (ordinaryValues κ μ) (univ T κ μ)) ∧
      {κ : Cardinal.{u} | ℵ₀ ≤ κ ∧ number T κ κ ordinary = 1} = commonSpectrum := by
  obtain ⟨L,T,hL,hT,hq,he,hu,hs⟩ := relational_witness.{u}
  have eq (κ μ : Cardinal.{u}) : number T κ μ ordinary = univ T κ μ := by
    have e : sizes T κ μ ordinary = sizes T κ μ elem := by
      apply Set.Subset.antisymm
      · apply sizes_weaken
        rintro B H ⟨f⟩
        obtain ⟨i,_⟩ := he B H f
        exact ⟨i⟩
      · exact sizes_weaken (fun _ _ h => h.map ElementaryEmbedding.toEmbedding)
    exact congrArg sInf e
  refine ⟨L,T,hL,hT,hq,joint_embedding hT,amalgamation hT he,?_,?_⟩
  · intro κ μ hk hm
    refine ⟨eq κ μ,⟨L,T,hT,eq κ μ⟩,?_⟩
    rintro χ ⟨K,S,hS,rfl⟩
    have h : number S κ μ ordinary ≤ univ S κ μ :=
      csInf_le' (sizes_weaken (fun _ _ h => h.map ElementaryEmbedding.toEmbedding)
        (size_attained hS hk hm))
    rw [hu κ μ hk hm]
    exact h.trans (maximal (witness 3) hS hk hm)
  · rw [← hs]
    ext κ
    exact and_congr_right fun _ => by rw [eq]

end LeastSpectrum

end

/-!
## A countable graph witnessing all the conclusions at once

The edge condition says no adjacent vertices both have three distinct
neighbours. The finite-subgraph condition is expressed using Mathlib's
`SimpleGraph.Subgraph.degree`. The bound applies even to subgraphs with
edges deleted. The last conjunct retains the original index type of
every covering family.
-/
noncomputable section
namespace LeastSpectrum
open FirstOrder FirstOrder.Language Cardinal
universe u v w

def SubgraphBound {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ (F : G.Subgraph) (hf : F.verts.Finite), F.verts.Nonempty →
    ∃ x ∈ F.verts, let _ := (hf.subset (F.neighborSet_subset_verts x)).fintype
                   F.degree x ≤ 2

theorem TwoDegenerate.subgraphs {V : Type u} {G : SimpleGraph V}
    (h : TwoDegenerate G.Adj) : SubgraphBound G := by
  intro F hf hn
  obtain ⟨x,hx,hb⟩ := h hf.toFinset (by simpa using hn)
  refine ⟨x,hf.mem_toFinset.mp hx,?_⟩
  intro _
  rw [← SimpleGraph.Subgraph.finset_card_neighborSet_eq_degree]
  apply hb
  · intro y hy
    exact hf.mem_toFinset.mpr (F.neighborSet_subset_verts x (Set.mem_toFinset.mp hy))
  · intro y hy
    exact F.adj_sub (show F.Adj x y from Set.mem_toFinset.mp hy)

/-- Theorem 1, with a graph on the natural numbers.
It holds for every natural g and hence in particular for every g ≥ 3. -/
theorem graph_universality (g : ℕ) :
    ∃ G : SimpleGraph ℕ,
    let S := @Language.completeTheory Language.graph ℕ G.structure
    Eligible S ∧
    (∀ (H : Type u) [Language.graph.Structure H] [H ⊨ S],
      ∃ _ : H ⊨ Theory.simpleGraph,
        (g : ℕ∞) ≤ (simpleGraphOfStructure H).egirth ∧
        Sparse (edge (V := H)) ∧ SubgraphBound (simpleGraphOfStructure H)) ∧
    (∀ κ μ : Cardinal.{u}, ℵ₀ ≤ κ → κ ≤ μ →
      number S κ μ weak = number S κ μ induced ∧
      number S κ μ induced = univ S κ μ ∧
      IsGreatest (values κ μ) (univ S κ μ)) ∧
    spectrum.{u} S = commonSpectrum ∧
    ∀ (L : Language.{v,w}) (T : L.Theory), Eligible T →
      ∀ (κ μ : Cardinal.{u}) (I : Type u),
        Covers S κ μ weak I → Covers T κ μ elem I := by
  obtain ⟨G,hG⟩ := countable_witness g
  refine ⟨G,?_⟩
  dsimp only
  rw [hG]
  obtain ⟨he,hb,hm,hs⟩ := graph_spec.{u} g
  refine ⟨he,?_,hm,hs,fun _ _ ht _ _ _ => same_index g ht⟩
  intro H _ _
  obtain ⟨hsimple,hg,hsparse,hd⟩ := hb H
  exact ⟨hsimple,hg,hsparse,TwoDegenerate.subgraphs (G := simpleGraphOfStructure H) hd⟩

end LeastSpectrum

end
