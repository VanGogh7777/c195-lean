/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import C195CanonicalCost
public import C195CanonicalMovie

/-! # The full six inequalities of Eq. (5) on the specified canonical law
This is one component of the headline Challenge. The signed Palm and proper-path
observables are separate requirements and are not asserted to follow from these rates. -/
@[expose] public section
noncomputable section
namespace C195Palomar
open MeasureTheory Set
open scoped ENNReal NNReal

def reach (k : ℕ) (v z : ℝ) := ((k:ℝ)+1)*v+(k:ℝ)*z
def width (k : ℕ) (u v z c : ℝ) := 2*reach k v z+u+Ideal.hi c+Real.log 2
def times (u v : ℝ) : Set ℝ≥0 := {t | u<(t:ℝ) ∧ (t:ℝ)≤v}
def expLaw : Measure ℝ≥0 :=
  ((volume.restrict (Ioi (0:ℝ))).map Real.toNNReal).withDensity (fun t => ENNReal.ofReal (Real.exp (-(t:ℝ))))
def theta (k : ℕ) (u v z : ℝ) :=
  expLaw (times u v)^(Finset.Icc (-(k:ℤ)) ((k:ℤ)+1)).card *
  expLaw (times 0 z)^((Finset.Icc (-(k:ℤ)) (k:ℤ)).erase 0).card
def gain (k : ℕ) (u v z c : ℝ) : ℝ≥0∞ :=
  (2:ℝ≥0∞)⁻¹ * (ENNReal.ofReal u * (theta k u v z * ENNReal.ofReal (Real.exp (-(Ideal.hi c+Real.log 2)))))
def perGuard (k : ℕ) (u v z c : ℝ) := (gain k u v z c).toReal/u
def sigmaLower (k : ℕ) (u v z c : ℝ) :=
  (Ideal.hi c)^2*perGuard k u v z c*(gain k u v z c).toReal/64/2
def jumpLower (k : ℕ) (u v z c : ℝ) :=
  (Ideal.hi c)^2*u*(perGuard k u v z c)^2*(3*Real.log 3-2)/8
def peakLower (k : ℕ) (u v z c : ℝ) :=
  (Ideal.hi c)*(u*perGuard k u v z c)^2*Real.log (45/13)/256

def SixRates {W : ℝ} (I : Measure (Icc 0 W → Bool)) (ε s j p S J P : ℝ) : Prop :=
  (ENNReal.ofReal (s/ε) ≤ optCost I ε Model.diss ∧ optCost I ε Model.diss ≤ ENNReal.ofReal (S/ε)) ∧
  (ENNReal.ofReal (j/ε) ≤ optCost I ε Model.jumps ∧ optCost I ε Model.jumps ≤ ENNReal.ofReal (J/ε)) ∧
  (ENNReal.ofReal (p/ε^2) ≤ optCost I ε Model.peak ∧ optCost I ε Model.peak ≤ ENNReal.ofReal (P/ε^2))

/-- A single epsilon-dependent competitor, not three unrelated optimizing sequences. -/
structure SameWitness {W : ℝ} (I : Measure (Icc 0 W → Bool)) (ε S J P : ℝ) (M : Model) : Prop where
  movie : eventTV I (M.movie W) ≤ ENNReal.ofReal ε
  entropy : M.diss ≤ ENNReal.ofReal (S/ε)
  jumps : M.jumps ≤ ENNReal.ofReal (J/ε)
  peak : M.peak ≤ ENNReal.ofReal (P/ε^2)
  positive : let _:=M.finite; ∀ x,0<M.rates.π x
  bidirected : let _:=M.finite; ∀ x y, 0<M.rates.rate x y ↔ 0<M.rates.rate y x
  two_steps : let _:=M.finite; ∀ x y,0<M.rates.rate x y ∨ ∃ t,0<M.rates.rate x t ∧ 0<M.rates.rate t y
  occupancy : let _ := M.ms
    ∀ b t,M.path {f | M.label (f.val t)=b}=(1/2:ℝ≥0∞)
  coordinate_reverse : let _ := M.ms
    (((M.path.map Subtype.val).map (fun f t=>M.label (f t))).map (fun f t=>f (-t))) =
      (M.path.map Subtype.val).map (fun f t=>M.label (f t))

/-- The independent rate component, including the *literal* lower constants. -/
def CoreRatesClaim : Prop :=
  ∀ (k : ℕ) (c : ℝ), Real.log (3/2)≤c → ∀ (u v z τ : ℝ), 0<u → u<v →
  v≤Ideal.threshold (2^(k+1)) 1 → 0<z → 0<τ → τ<Ideal.lo c → z≤τ →
  ∃ S J P δ : ℝ,0<S ∧ 0<J ∧ 0<P ∧ 0<δ ∧
  (0<sigmaLower k u v z c ∧ 0<jumpLower k u v z c ∧ 0<peakLower k u v z c) ∧
  ∀ ε : ℝ,0<ε → ε≤δ →
  let I := Ideal.target k c (width k u v z c)
  SixRates I ε (sigmaLower k u v z c) (jumpLower k u v z c) (peakLower k u v z c) S J P ∧
  ∃ M : Model, SameWitness I ε S J P M

end C195Palomar
