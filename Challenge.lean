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

Universality spectra are ordered by inclusion. A cardinal belongs to a
spectrum if it is infinite and admits a universal model for elementary
embeddings. The comparison ranges over complete theories in countable
languages with an infinite model. The two cardinals in a covering problem
are the input size and the host size.
-/

@[expose] public section
noncomputable section
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
namespace LeastSpectrum
universe u v w

/-- A binary relation on the vertex set. -/
abbrev Rel (V : Type u) := V → V → Prop

/-- Adjacency in the language of graphs. -/
def edge {V : Type u} [Language.graph.Structure V] (x y : V) : Prop :=
  RelMap adj ![x, y]

/-- An injective edge-preserving map, with no restriction on nonedges. -/
structure Weak {V : Type u} {W : Type v} (R : Rel V) (S : Rel W) (f : V → W) : Prop where
  inj : Function.Injective f
  map : ∀ ⦃x y⦄, R x y → S (f x) (f y)

variable {V : Type u}
namespace Test

/-- At least n distinct neighbours of a vertex. -/
def High (R : Rel V) (n : ℕ) (a : V) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ ∀ i, R a (f i)
end Test
open Test

/-- Every edge has an endpoint with at most two neighbours. -/
def Sparse (R : Rel V) : Prop := ∀ ⦃x y⦄, R x y → High R 3 x → ¬High R 3 y

/-- Every nonempty finite subgraph has a vertex of degree at most two. -/
def SubgraphBound {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ (F : G.Subgraph) (hf : F.verts.Finite), F.verts.Nonempty →
    ∃ x ∈ F.verts, let _ := (hf.subset (F.neighborSet_subset_verts x)).fintype
                   F.degree x ≤ 2

variable {L : Language.{v,w}} {T : L.Theory}
/-- Countable complete theories with an infinite model. -/
def Eligible (T : L.Theory) : Prop :=
  Countable L.Symbols ∧ T.IsComplete ∧ ∃ M : Theory.ModelType.{v,w,max v w} T, Infinite M

/-- Existence of an elementary embedding. -/
def elem (A B : Theory.ModelType.{v,w,u} T) := Nonempty (A ↪ₑ[L] B)

/-- Existence of an induced graph embedding. -/
def induced {S : Language.graph.Theory} (A B : Theory.ModelType.{0,0,u} S) :=
  Nonempty (A ↪[Language.graph] B)

/-- Existence of a weak graph embedding. -/
def weak {S : Language.graph.Theory} (A B : Theory.ModelType.{0,0,u} S) :=
  ∃ f : A → B, Weak edge edge f

/-- A comparison of models of the same theory. -/
abbrev Comparison (T : L.Theory) := Theory.ModelType.{v,w,u} T → Theory.ModelType.{v,w,u} T → Prop

/-- An indexed family of μ-sized models receiving all κ-sized models via R. -/
def Covers (T : L.Theory) (κ μ : Cardinal.{u}) (R : Comparison.{u,v,w} T) (I : Type u) : Prop :=
  ∃ F : I → Theory.ModelType.{v,w,u} T, (∀ i, #(F i) = μ) ∧
    ∀ B : Theory.ModelType.{v,w,u} T, #B = κ → ∃ i, R B (F i)

/-- The possible cardinalities of covering families. -/
def sizes (T : L.Theory) (κ μ : Cardinal.{u}) (R : Comparison.{u,v,w} T) : Set Cardinal.{u} :=
  {χ | ∃ I : Type u, #I = χ ∧ Covers T κ μ R I}

/-- The least covering cardinal. The proof establishes attainment for the relevant sizes. -/
def number (T : L.Theory) (κ μ : Cardinal.{u}) (R : Comparison.{u,v,w} T) : Cardinal.{u} :=
  sInf (sizes T κ μ R)

/-- The covering number for elementary embeddings. -/
abbrev univ (T : L.Theory) (κ μ : Cardinal.{u}) := number T κ μ elem

/-- Infinite cardinals with a universal model. -/
def spectrum (T : L.Theory) : Set Cardinal.{u} := {κ | ℵ₀ ≤ κ ∧ univ T κ κ = 1}

/-- Covering numbers of all eligible theories at the given sizes. -/
def values (κ μ : Cardinal.{u}) : Set Cardinal.{u} :=
  {χ | ∃ (L : Language.{0,0}) (T : L.Theory), Eligible T ∧ univ T κ μ = χ}

/-- The intersection of the elementary universality spectra of the eligible theories. -/
def commonSpectrum : Set Cardinal.{u} :=
  {κ | ∀ (L : Language.{0,0}) (T : L.Theory), Eligible T → κ ∈ spectrum T}

/-- One sparse graph realizes the least spectrum and the largest covering numbers,
even for weak graph embeddings, with any prescribed lower bound on girth. -/
theorem sparse_graph_spectrum (g : ℕ) :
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
        Covers S κ μ weak I → Covers T κ μ elem I := by sorry

namespace Arrays

/-- An ordinary first-order embedding. -/
def ordinary {K : Language.{v,w}} {A : K.Theory}
    (B N : Theory.ModelType.{v,w,u} A) := Nonempty (B ↪[K] N)

/-- Any two models embed into a third. -/
def JEP {A : Language.{v,w}} (T : A.Theory) : Prop :=
  ∀ B M : Theory.ModelType.{v,w,u} T, ∃ N : Theory.ModelType.{v,w,u} T,
    ordinary B N ∧ ordinary M N

variable {L : Language.{0,0}}

/-- Embeddings from a common model can be amalgamated. -/
def Amalgamates (T : L.Theory) : Prop :=
  ∀ (A B N : Theory.ModelType.{0,0,u} T) (e : A ↪[L] B) (f : A ↪[L] N),
    ∃ (J : Theory.ModelType.{0,0,u} T) (i : B ↪[L] J) (j : N ↪[L] J),
      ∀ a, i (e a) = j (f a)
end Arrays
namespace Bounded
/-- Every formula on a finite variable list has a quantifier-free
equivalent on that very list, including when it is empty. -/
def Eliminates (T : L.Theory) : Prop :=
  ∀ (n : ℕ) (p : L.Formula (Fin n)), ∃ q : L.Formula (Fin n), q.IsQF ∧ (p ⇔[T] q)
end Bounded

open Arrays Bounded

/-- Covering numbers for ordinary embeddings of eligible theories. -/
def ordinaryValues (κ μ : Cardinal.{u}) : Set Cardinal.{u} :=
  {χ | ∃ (L : Language.{0,0}) (T : L.Theory), Eligible T ∧ number T κ μ ordinary = χ}

/-- A relational theory with quantifier elimination, joint embedding and amalgamation
attains the maximum for ordinary embeddings. -/
theorem relational_spectrum :
    ∃ (L : Language.{0,0}) (T : L.Theory),
      L.IsRelational ∧ Eligible T ∧ Eliminates T ∧ JEP.{u} T ∧ Amalgamates.{u} T ∧
      (∀ κ μ : Cardinal.{u}, ℵ₀ ≤ κ → κ ≤ μ →
        number T κ μ ordinary = univ T κ μ ∧
        IsGreatest (ordinaryValues κ μ) (univ T κ μ)) ∧
      {κ : Cardinal.{u} | ℵ₀ ≤ κ ∧ number T κ κ ordinary = 1} = commonSpectrum := by sorry

namespace Sums
variable {L : Language.{u,u}} {T A : L.Theory} {κ μ : Cardinal.{u}}
variable {B : Type u} {n : ℕ}

/-- Adjoin a binary symbol for belonging to the same summand. -/
abbrev Plus (L : Language.{u,u}) := L.sum Language.graph

/-- All relation symbols have positive arity. -/
def Positive (L : Language.{u,u}) : Prop := ∀ {n}, L.Relations n → 0 < n

/-- The original relations in the expanded language. -/
abbrev loc (R : L.Relations n) : (Plus L).Relations n := Sum.inl R

/-- The additional binary symbol. -/
abbrev E (L : Language.{u,u}) : (Plus L).Relations 2 := Sum.inr adj

/-- Membership in the same class. -/
def same (L : Language.{u,u}) [ (Plus L).Structure B ] (a b : B) :=
  RelMap (E L) ![a,b]

/-- A presentation as disjoint nonempty classes, with the original relations internal to each class. -/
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

/-- The sentence has a model satisfying A. -/
def Possible (A : L.Theory) (p : L.Sentence) :=
  ∃ M : Theory.ModelType.{u,u,u} A, M ⊨ p

/-- Each class models A. Every possible sentence holds in infinitely many classes. -/
structure Dense (A : L.Theory) [(Plus L).Structure B] (C : Chart L B) : Prop where
  models : ∀ i, C.X i ⊨ A
  fresh : ∀ (p : L.Sentence), Possible A p → ∀ s : Finset C.I, ∃ i ∉ s, C.X i ⊨ p
/-- Structures on the fixed domain κ.out, including proof of modelhood. -/
structure On (T : L.Theory) (κ : Cardinal.{u}) where
  str : L.Structure κ.out
  model : @Theory.Model L κ.out str T
  ne : Nonempty κ.out

/-- View a structure on the fixed carrier as a model. -/
def On.obj (x : On T κ) : Theory.ModelType.{u,u,u} T :=
  @Theory.ModelType.of L T κ.out x.str x.model x.ne

/-- An infinite positive-arity language and a satisfiable theory requiring infinity. -/
structure Setup (A : L.Theory) : Prop where
  positive : Positive L
  large : ℵ₀ ≤ L.card
  sat : A.IsSatisfiable
  inf : L.infiniteTheory ⊆ A

/-- Complete consistent extensions of A. -/
abbrev Point (A : L.Theory) := {T : L.Theory // A ⊆ T ∧ T.IsMaximal}

/-- A partial selection of models on κ.out, supported on at most κ completions. -/
structure Profile (A : L.Theory) (κ : Cardinal.{u}) where
  support : Set (Point A)
  small : #support ≤ κ
  val : ∀ t : support, On t.val.val κ

namespace Profile

/-- The model in a selected coordinate. -/
abbrev coord (p : Profile A κ) (t : p.support) := (p.val t).obj

/-- Domain inclusion and an elementary embedding in each occupied coordinate. -/
def Below (p : Profile A κ) (q : Profile A μ) :=
  ∀ t : p.support, ∃ s : q.support, t.val = s.val ∧ Nonempty (p.coord t ↪ₑ[L] q.coord s)
end Profile

/-- Cardinalities of families of μ-profiles covering all κ-profiles. -/
def ProductSizes (A : L.Theory) (κ μ : Cardinal.{u}) : Set Cardinal.{u} :=
  {χ | ∃ Q : Set (Profile A μ), #Q = χ ∧ ∀ p : Profile A κ, ∃ q ∈ Q, p.Below q}

/-- The covering number of a dense disjoint sum is the minimum for the profile order.
One universal host exists exactly under the stated size and spectrum conditions. -/
theorem disjoint_sum_spectrum [L.IsRelational] (a : Setup A) :
    ∃ S : (Plus L).Theory, S.IsComplete ∧
      (∀ M : Theory.ModelType.{u,u,u} S, ∃ C : Chart L M, Dense A C) ∧
      ∀ κ μ : Cardinal.{u}, L.card ≤ κ → κ ≤ μ →
        IsLeast (ProductSizes A κ μ) (univ S κ μ) ∧
        (κ ∈ spectrum S ↔ #(Point A) ≤ κ ∧ ∀ t : Point A, κ ∈ spectrum t.val) := by sorry

end Sums
namespace Limit
variable {L : Language.{u,u}} {T : L.Theory}

/-- Every fixed complete theory with infinite models has arbitrarily large universal
cardinals where a theory in a possibly larger language lacks a universal model. -/
theorem language_bound (ht : T.IsComplete)
    (hi : ∃ M : Theory.ModelType.{u,u,u} T, Infinite M) (θ : Cardinal.{u}) :
    ∃ κ ≥ θ, κ ∈ spectrum T ∧ ∃ (K : Language.{u,u}) (S : K.Theory),
      K.card ≤ κ ∧ S.IsComplete ∧ (∃ M : Theory.ModelType.{u,u,u} S, Infinite M) ∧ κ ∉ spectrum S := by sorry

end Limit
end LeastSpectrum

end
