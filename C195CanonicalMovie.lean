/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.ZMod.Basic

/-! # Explicit ideal binary movie for C195
The finite-word index, parity stencil, two duration rows, mixture of product measures,
and stationary length-biased suspension are fixed, never chosen by the solution. -/
@[expose] public section
noncomputable section
namespace C195Palomar.Ideal
open MeasureTheory Set
open scoped ENNReal NNReal
open Classical
abbrev Word (k : ℕ) := Fin (k+1) → ZMod 2
abbrev Env (k : ℕ) := ℤ → Word k
abbrev Ix := Bool × ℤ
abbrev Holds := Ix → ℝ≥0
abbrev Lengths := ℤ → ℝ≥0
abbrev Origin := Lengths × ℝ

def alphabet (k : ℕ) : Bool → Type | false => Word k | true => ZMod 2

def threshold (N i : ℕ) := -Real.log (1-(i:ℝ)/N)
def above (s t : ℝ) : ℝ := if s<t then 1 else 0
def survive (N i : ℕ) (t : ℝ) : ℝ := if i=0 then 1 else if N ≤ i then 0 else above (threshold N i) t
def wordIndex (k : ℕ) : Word k ≃ Fin (2^(k+1)) :=
  ((Fin.revPerm (n:=k+1)).arrowCongr (Equiv.refl (Fin 2))).trans finFunctionFinEquiv
def wordRow (k : ℕ) (t : ℝ) (x : Word k) : ℝ :=
  let i := wordIndex k x
  survive (2^(k+1)) i t - survive (2^(k+1)) (i+1) t
def lo (c : ℝ) := c - Real.log (3/2)
def hi (c : ℝ) := c + Real.log 2
def pulse (c t : ℝ) := above (lo c) t - 2*above c t + above (hi c) t
def parityRow (c t : ℝ) (j : ZMod 2) : ℝ := (1+(if j=0 then 1 else (-1))*pulse c t)/2

def row (k : ℕ) (c : ℝ) (b : Bool) : ℝ → alphabet k b → ℝ := match b with
  | false => wordRow k
  | true => parityRow c

def mark (k : ℕ) (w : Env k) (i : Ix) : alphabet k i.1 :=
  let buf : Fin (2*k+1+1) → Word k := fun a => w (i.2 + a.val - k)
  match i.1 with
  | false => buf ⟨k,by omega⟩
  | true => (∑ j : Fin (k+1), (buf ⟨k-j.val,by omega⟩ j + buf ⟨k+1+j.val,by omega⟩ j) : ZMod 2)

def wordLaw (k : ℕ) : Measure (Word k) := (Fintype.card (Word k):ℝ≥0∞)⁻¹ • Measure.count
instance (k : ℕ) : IsProbabilityMeasure (wordLaw k) where
  measure_univ := by simp [wordLaw,Measure.count_apply_finite,ENNReal.inv_mul_cancel]
def iid (k : ℕ) : Measure (Env k) := Measure.infinitePi (fun _ : ℤ => wordLaw k)

/-- Explicit normalized conditional holding-time density in exponential age. -/
def dwell (k : ℕ) (c : ℝ) (b : Bool) (m : alphabet k b) : Measure ℝ≥0 :=
  let w := row k c b
  let mass := ∫ t : ℝ in Ioi 0, Real.exp (-t)*w t m
  ((volume.restrict (Ioi (0:ℝ))).map Real.toNNReal).withDensity
    (fun t => ENNReal.ofReal (Real.exp (-(t:ℝ))*w t m/mass))
def siteLaw (k : ℕ) (c : ℝ) (w : Env k) (i : Ix) := dwell k c i.1 (mark k w i)

/-- A total expression; on all admissible parameters the true branch is proved in the bridge. -/
def productOrZero {ι S : Type*} [MeasurableSpace S] (μ : ι → Measure S) : Measure (ι → S) :=
  if h : ∀ i, IsProbabilityMeasure (μ i) then letI := h; Measure.infinitePi μ else 0

def indexed (k : ℕ) (c : ℝ) : Measure Holds := (iid k).bind (fun w => productOrZero (siteLaw k c w))
def slot (b : Bool) (n : ℤ) : Ix := let j := n+(if b then 1 else 0); (decide (j%2=1),j/2)
def center (b : Bool) (v : Holds) : Lengths := fun n => v (slot b n)
def atCross (k : ℕ) (c : ℝ) (b : Bool) := (indexed k c).map (center b)
def inside : Set Origin := {p | 0<p.2 ∧ p.2<(p.1 0:ℝ)}
def ordinary (k : ℕ) (c : ℝ) (b : Bool) := ((atCross k c b).prod (volume : Measure ℝ)).restrict inside
def edge (v : Lengths) : ℤ → ℝ
  | .ofNat n => ∑ j ∈ Finset.range n,(v j:ℝ)
  | .negSucc n => -(∑ j ∈ Finset.range (n+1),(v (Int.negSucc j):ℝ))
def paintAt (b : Bool) (p : Origin) (t : ℝ) : Bool :=
  decide (∃ n : ℤ, (slot b n).1=true ∧ edge p.1 n≤p.2+t ∧ p.2+t<edge p.1 (n+1))
def phaseFilm (k : ℕ) (c : ℝ) (b : Bool) : Measure (ℝ → Bool) := (ordinary k c b).map (paintAt b)
def film (k : ℕ) (c : ℝ) : Measure (ℝ → Bool) :=
  ((2:ℝ≥0∞)⁻¹) • phaseFilm k c false + ((2:ℝ≥0∞)⁻¹) • phaseFilm k c true
def target (k : ℕ) (c W : ℝ) : Measure (Icc 0 W → Bool) :=
  (film k c).map (fun f t => f ((t:ℝ)+0))

end C195Palomar.Ideal
