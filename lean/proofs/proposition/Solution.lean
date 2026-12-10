import Target

open FukaiCoprimality Polynomial

private abbrev emptyGraph : SimpleGraph (Fin 2) := ⊥
private abbrev removed : Finset (Fin 2) := {0}

private theorem noClaw : ClawFree emptyGraph := by
  intro v a b c _ _ _ h
  simpa using h

private theorem noEvenHole : EvenHoleFree emptyGraph := by
  intro m hm _ f _ h
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hcycle : (i.val + 1) % m = j.val := by
    simp [i, j, Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hp := (h i j).mpr (Or.inl hcycle)
  simpa using hp

private theorem isSimplicial : Simplicial emptyGraph removed := by
  constructor
  · simp [removed]
  · intro j hj
    have h : j = 0 := Finset.mem_singleton.mp hj
    subst j
    simp [removed, SimpleGraph.neighborFinset]

private theorem fullPolynomial (b : Fin 2 → ℝ) :
    P emptyGraph Finset.univ b =
      (1 - C (b 0 ^ 2) * X) * (1 - C (b 1 ^ 2) * X) := by
  have hconfig : configurations emptyGraph Finset.univ =
      {∅, {0}, {1}, {0, 1}} := by decide
  rw [P, hconfig,
    Finset.sum_insert (by decide : (∅ : Finset (Fin 2)) ∉ ({ {0}, {1}, {0, 1} } : Finset (Finset (Fin 2)))),
    Finset.sum_insert (by decide : ({0} : Finset (Fin 2)) ∉ ({ {1}, {0, 1} } : Finset (Finset (Fin 2)))),
    Finset.sum_insert (by decide : ({1} : Finset (Fin 2)) ∉ ({ {0, 1} } : Finset (Finset (Fin 2))))]
  simp [show (0 : Fin 2) ≠ 1 by decide]
  ring

private theorem remainingPolynomial (b : Fin 2 → ℝ) :
    P emptyGraph (Finset.univ \ removed) b = 1 - C (b 1 ^ 2) * X := by
  have hconfig : configurations emptyGraph (Finset.univ \ removed) =
      {∅, {1}} := by decide
  rw [P, hconfig]
  simp
  ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨q, hq, hcop⟩ := h 2 emptyGraph removed noClaw noEvenHole isSimplicial
  have hprod : q * MvPolynomial.X (1 : Fin 2) ≠ 0 :=
    mul_ne_zero hq (MvPolynomial.X_ne_zero _)
  have hex : ∃ b : Fin 2 → ℝ, MvPolynomial.eval b (q * MvPolynomial.X 1) ≠ 0 := by
    by_contra! hn
    apply hprod
    apply MvPolynomial.funext
    intro b
    simpa using hn b
  obtain ⟨b, hb⟩ := hex
  simp only [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hb
  obtain ⟨hbq, hb1⟩ := hb
  let x : ℂ := (↑(b 1 ^ 2) : ℂ)⁻¹
  have hb1c : (↑(b 1) : ℂ) ≠ 0 := by
    exact_mod_cast hb1
  have hroot : (1 - C (b 1 ^ 2) * X : ℝ[X]).aeval x = 0 := by
    simp [x, hb1c]
  apply hcop b hbq x
  constructor
  · rw [fullPolynomial, map_mul, hroot, mul_zero]
  · rw [remainingPolynomial, hroot]
