import Mathlib

open scoped BigOperators
open Polynomial

/-- No induced claw with three distinct, mutually nonadjacent leaves. -/
def FukaiCoprimality.ClawFree {α : Type*} (G : SimpleGraph α) : Prop :=
  ∀ v a b c : α, a ≠ b → a ≠ c → b ≠ c →
    G.Adj v a → G.Adj v b → G.Adj v c →
    ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False

/-- No induced cycle of even length at least four. -/
def FukaiCoprimality.EvenHoleFree {α : Type*} (G : SimpleGraph α) : Prop :=
  ∀ m : ℕ, 4 ≤ m → Even m → ∀ f : Fin m → α, Function.Injective f →
    ¬ (∀ i j : Fin m, G.Adj (f i) (f j) ↔
      ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val))

/-- A clique with the closed-neighborhood property on p. 3. -/
def FukaiCoprimality.Simplicial {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (K : Finset α) : Prop :=
  G.IsClique (K : Set α) ∧
    ∀ j ∈ K, G.IsClique ((insert j (G.neighborFinset j) \ K : Finset α) : Set α)

/-- The independent subsets of the vertex set U. -/
def FukaiCoprimality.configurations {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (U : Finset α) : Finset (Finset α) :=
  U.powerset.filter fun S => G.IsIndepSet (S : Set α)

/-- Eq. (7) for the subgraph induced by U. -/
noncomputable def FukaiCoprimality.P {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (U : Finset α) (b : α → ℝ) : ℝ[X] :=
  ∑ S ∈ FukaiCoprimality.configurations G U, ∏ j ∈ S, -(C (b j ^ 2)) * X

/-- Footnote [80] with genericity taken in the real coupling parameters. -/
def wishpool_target_prop : Prop :=
  ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (K : Finset (Fin n)),
    FukaiCoprimality.ClawFree G → FukaiCoprimality.EvenHoleFree G →
    FukaiCoprimality.Simplicial G K →
    ∃ q : MvPolynomial (Fin n) ℝ, q ≠ 0 ∧
      ∀ b : Fin n → ℝ, MvPolynomial.eval b q ≠ 0 →
        ∀ x : ℂ, ¬ ((FukaiCoprimality.P G Finset.univ b).aeval x = 0 ∧
          (FukaiCoprimality.P G (Finset.univ \ K) b).aeval x = 0)
