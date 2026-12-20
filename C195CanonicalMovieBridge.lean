/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import C195CanonicalMovie
public import LeanPool.BinaryMovieApproximation.WitnessExact

/-! # Exact identification with the native C195 target law. Solution-side only. -/
@[expose] public section
noncomputable section
namespace C195Palomar.Ideal
open MeasureTheory Set
open scoped ENNReal NNReal
variable (k : ℕ) (c : ℝ) (hc : Real.log (3/2) ≤ c)

theorem site_eq (w : Env k) (i : Ix) :
    siteLaw k c w i = A62U12.Ideal.siteLaw k c hc w i := by
  obtain ⟨b,n⟩ := i
  cases b <;> rfl

include hc in
theorem universal_site_probability (w : Env k) (i : Ix) :
    IsProbabilityMeasure (siteLaw k c w i) := by
  rw [site_eq k c hc]
  infer_instance

theorem productOrZero_eq {ι S : Type*} [MeasurableSpace S]
    (μ : ι → Measure S) [h : ∀ i, IsProbabilityMeasure (μ i)] :
    productOrZero μ = Measure.infinitePi μ := by
  classical
  simp only [productOrZero, dite_eq_left h]

theorem cond_eq (w : Env k) :
    productOrZero (siteLaw k c w) = A62U12.Ideal.conditional k c hc w := by
  rw [show siteLaw k c w = A62U12.Ideal.siteLaw k c hc w from funext (site_eq k c hc w)]
  exact productOrZero_eq _

theorem indexed_eq : indexed k c = A62U12.Ideal.indexed k c hc := by
  unfold indexed A62U12.Ideal.indexed
  rw [show (fun w => productOrZero (siteLaw k c w)) = A62U12.Ideal.conditional k c hc
    from funext (cond_eq k c hc)]; rfl

theorem ordinary_eq (b : Bool) : ordinary k c b = A62U12.Ideal.ordinary k c hc b := by
  unfold ordinary atCross A62U12.Ideal.ordinary A62U12.Ideal.atCross
  rw [indexed_eq k c hc]; rfl

theorem phase_eq (b : Bool) : phaseFilm k c b = A62U12.Ideal.phaseFilm k c hc b := by
  unfold phaseFilm A62U12.Ideal.phaseFilm
  rw [ordinary_eq k c hc]; rfl

theorem film_eq : film k c = A62U12.Ideal.idealFilm k c hc := by
  unfold film A62U12.Ideal.idealFilm
  rw [phase_eq k c hc,phase_eq k c hc]

theorem target_eq (W : ℝ) : target k c W = C195.JoinedRates.targetMovie k c hc W := by
  unfold target C195.JoinedRates.targetMovie
  rw [film_eq k c hc]; rfl

end C195Palomar.Ideal
