module

public import LeastSpectrum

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
        Covers S κ μ weak I → Covers T κ μ elem I := graph_universality g

open Arrays Bounded

/-- A relational theory with quantifier elimination, joint embedding and amalgamation
attains the maximum for ordinary embeddings. -/
theorem relational_spectrum :
    ∃ (L : Language.{0,0}) (T : L.Theory),
      L.IsRelational ∧ Eligible T ∧ Eliminates T ∧ JEP.{u} T ∧ Amalgamates.{u} T ∧
      (∀ κ μ : Cardinal.{u}, ℵ₀ ≤ κ → κ ≤ μ →
        number T κ μ ordinary = univ T κ μ ∧
        IsGreatest (ordinaryValues κ μ) (univ T κ μ)) ∧
      {κ : Cardinal.{u} | ℵ₀ ≤ κ ∧ number T κ κ ordinary = 1} = commonSpectrum := ordinary_comparison

namespace Sums
variable {L : Language.{u,u}} {T A : L.Theory} {κ μ : Cardinal.{u}}

/-- The covering number of a dense disjoint sum is the minimum for the profile order.
One universal host exists exactly under the stated size and spectrum conditions. -/
theorem disjoint_sum_spectrum [L.IsRelational] (a : Setup A) :
    ∃ S : (Plus L).Theory, S.IsComplete ∧
      (∀ M : Theory.ModelType.{u,u,u} S, ∃ C : Chart L M, Dense A C) ∧
      ∀ κ μ : Cardinal.{u}, L.card ≤ κ → κ ≤ μ →
        IsLeast (ProductSizes A κ μ) (univ S κ μ) ∧
        (κ ∈ spectrum S ↔ #(Point A) ≤ κ ∧ ∀ t : Point A, κ ∈ spectrum t.val) := by
  refine ⟨sumTheory a, sum_complete a, has_chart a, ?_⟩
  intro κ μ hl hm
  exact ⟨product_minimum a hl hm, (theorem4 a hl hm).2⟩

end Sums
namespace Limit
variable {L : Language.{u,u}} {T : L.Theory}

/-- Every fixed complete theory with infinite models has arbitrarily large universal
cardinals where a theory in a possibly larger language lacks a universal model. -/
theorem language_bound (ht : T.IsComplete)
    (hi : ∃ M : Theory.ModelType.{u,u,u} T, Infinite M) (θ : Cardinal.{u}) :
    ∃ κ ≥ θ, κ ∈ spectrum T ∧ ∃ (K : Language.{u,u}) (S : K.Theory),
      K.card ≤ κ ∧ S.IsComplete ∧ (∃ M : Theory.ModelType.{u,u,u} S, Infinite M) ∧ κ ∉ spectrum S := no_absolute_least ht hi θ

end Limit
end LeastSpectrum

end
