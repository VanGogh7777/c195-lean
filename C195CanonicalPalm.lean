/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import C195CanonicalEq5

/-! # Coordinate-independent path, Palm, and signed parity measurements -/
@[expose] public section
noncomputable section
namespace C195Palomar.Obs
open MeasureTheory Set
open scoped ENNReal NNReal
open Classical
abbrev Film := Path Bool
def shift {S : Type*} (d : ℝ) (f : Path S) : Path S :=
  ⟨fun t=>f.1 (t+d),by
    intro t
    obtain ⟨⟨b,B,q⟩,a,A,y,p⟩ := f.2 (t+d)
    exact ⟨⟨b-d,by linarith,fun s ts sb=>q (s+d) (by linarith) (by linarith)⟩,
      a-d,by linarith,y,fun s h j=>p (s+d) (by linarith) (by linarith)⟩⟩
def leftConst {S : Type*} (f : Path S) (t : ℝ) (x : S) := ∃ a<t,∀ s,a<s→s<t→f.1 s=x
theorem leftExists {S : Type*} (f : Path S) (t : ℝ) : ∃ x,leftConst f t x := by
  obtain ⟨a,A,x,h⟩ := (f.2 t).2
  exact ⟨x,a,A,h⟩
def leftVal {S : Type*} (f : Path S) (t : ℝ) : S := (leftExists f t).choose
theorem leftUnique {S : Type*} {f : Path S} {t : ℝ} {x y : S} (hx : leftConst f t x) (hy : leftConst f t y) : x=y := by
  obtain ⟨a,A,h⟩ := hx
  obtain ⟨b,B,q⟩ := hy
  obtain ⟨s,hs,st⟩ := exists_between (max_lt A B)
  exact (h s ((le_max_left ..).trans_lt hs) st).symm.trans (q s ((le_max_right ..).trans_lt hs) st)
def reverseProper {S : Type*} (f : Path S) : Path S :=
  ⟨fun t=>leftVal f (-t),by
    intro t
    obtain ⟨a,at',L⟩ := (leftExists f (-t)).choose_spec
    obtain ⟨b,bt,R⟩ := (f.2 (-t)).1
    refine ⟨⟨-a,by linarith,?_⟩,⟨-b,by linarith,f.val (-t),?_⟩⟩
    · intro s ts sa
      rcases ts.eq_or_lt with e|e
      · rw [e]
      · apply leftUnique (leftExists f (-s)).choose_spec
        exact ⟨a,by linarith,fun v av vs=>L v av (by linarith)⟩
    · intro s bs st
      apply leftUnique (leftExists f (-s)).choose_spec
      exact ⟨-t,by linarith,fun v av vs=>R v av.le (by linarith)⟩⟩
def colorFilm {S : Type*} (d : S→Bool) (f : Path S) : Film :=
  ⟨d ∘ f.1,fun t=>by
    obtain ⟨⟨b,B,h⟩,a,A,x,q⟩ := f.2 t
    exact ⟨⟨b,B,fun s ts sb=>congrArg d (h s ts sb)⟩,a,A,d x,fun s as' st=>congrArg d (q s as' st)⟩⟩
def Jump {S : Type*} (f : Path S) (x e : S) (t : ℝ) := x≠e ∧ f.1 t=e ∧ leftConst f t x
def trueCount (f : Film) : ℝ := ({t∈Ioc 0 1 | Jump f false true t} : Set ℝ).ncard
def allJumps (f : Film) (a b : ℝ) := {t∈Ioc a b | ∃ x e, Jump f x e t}
def trueTicks (f : Film) (a b : ℤ) : Finset ℝ :=
  if h : (allJumps f a b).Finite then h.toFinset else ∅
def physicalSort (f : Film) (a b : ℤ) := (trueTicks f a b).sort
def physicalN (a b : ℤ) (f : Film) := (physicalSort f a b).length
def physicalAt (a b : ℤ) (i : ℕ) (f : Film) : ℝ := (physicalSort f a b).getD i 0
def physicalAfter (a b : ℤ) (i : ℕ) (f : Film) : Bool := if i<physicalN a b f then f.1 (physicalAt a b i f) else false
def physicalCenters (a b : ℤ) (l r : ℕ) (f : Film) : Finset ℕ :=
  (Finset.range (physicalN a b f)).filter fun i=>
    l ≤ i ∧ i+r < physicalN a b f ∧ physicalAt a b i f∈Ioc 0 1 ∧ physicalAfter a b i f=true
def physicalBlock (a b : ℤ) (l r i : ℕ) (f : Film) (j : Fin (l+r+1)) := physicalAt a b (i-l+j.val) f
def durations {k : ℕ} (t : Fin (k+1) → ℝ) (i : Fin k) := t i.succ-t i.castSucc
def nativeMarks (a b : ℤ) (l r : ℕ) (G : Set (Fin (l+r)→ℝ)) (f : Film) : ℝ :=
  ∑ i∈physicalCenters a b l r f, if durations (physicalBlock a b l r i f)∈G then 1 else 0
def fullMarks (l r : ℕ) (G : Set (Fin (l+r)→ℝ)) (f : Film) : ℝ := ⨆ m : ℕ,nativeMarks (-(m:ℤ)) ((m:ℤ)+1) l r G f
def wholeMean (V : Measure Film) (l r : ℕ) (G : Set (Fin (l+r)→ℝ)) := ∫ f,fullMarks l r G f ∂V

def readWord (k : ℕ) (t : ℝ) : Ideal.Word k :=
  if h : ∃ w : Ideal.Word k, Ideal.wordRow k t w=1 then h.choose else 0
abbrev flankDim (k : ℕ) := 2*(k+1)-1
def outwardA (k : ℕ) (j : Fin (k+1)) : Fin (flankDim k) := ⟨2*j.val,by have h:=j.isLt; unfold flankDim;omega⟩
def evenOutward (k : ℕ) : Set (Fin (flankDim k)→ℝ) := {v | (∑ j : Fin (k+1), readWord k (v (outwardA k j)) j)=0}
def binGate (k : ℕ) (D : Set ℝ) : Set (Fin ((2*(k+1)-1)+2*(k+1))→ℝ) :=
  let m:=k+1
  {v | (fun i : Fin (2*m-1) => v ⟨2*m-1-(i.val+1),by have h:=i.isLt; omega⟩)∈evenOutward k ∧
    (fun i : Fin (2*m-1) => v ⟨2*m-1+(i.val+1),by have h:=i.isLt; omega⟩)∈evenOutward k ∧ v ⟨2*m-1,by omega⟩∈D}
def parityBin (V : Measure Film) (k : ℕ) (D : Set ℝ) :=
  wholeMean V (2*(k+1)-1) (2*(k+1)) (binGate k D) / (∫ f,trueCount f ∂V)
def nonproduct (V : Measure Film) (k : ℕ) (c : ℝ) : Prop :=
  ¬∃ p : ℝ,0≤p ∧ parityBin V k (Ioc c (Ideal.hi c))=p*expLaw.real (times c (Ideal.hi c)) ∧
    parityBin V k (Ioc (Ideal.hi c) (Ideal.hi c+Real.log 2))=p*expLaw.real (times (Ideal.hi c) (Ideal.hi c+Real.log 2))

def telegraph : Measure (ℝ→Bool) :=
  let holds := Ideal.productOrZero (fun _ : ℤ=>expLaw)
  let origin := (holds.prod (volume : Measure ℝ)).restrict Ideal.inside
  (2:ℝ≥0∞)⁻¹ • origin.map (Ideal.paintAt false) + (2:ℝ≥0∞)⁻¹ • origin.map (Ideal.paintAt true)
def restrictFilm (τ : ℝ) (f : ℝ→Bool) (t : Icc 0 τ) := f t
def shortMovie (Q : Measure Film) (τ : ℝ) := Q.map (readWindow id 0 τ ∘ Subtype.val)
def signedIx (l : ℕ) (i : ℕ) := Ideal.slot true ((i:ℤ)-l)

/-- The coordinate sigma algebra covers the native local-J1 Borel sets as well. -/
structure IdealChecks (k : ℕ) (c τ : ℝ) (Q : Measure Film) : Prop where
  exact : Q.map Subtype.val=Ideal.film k c
  uniqueLift : ∀ Q' : Measure Film,Q'.map Subtype.val=Ideal.film k c → Q'=Q
  stationary : ∀ a : ℝ,MeasurePreserving (shift a) Q Q
  reverse : Q.map reverseProper=Q
  ergodic : ∀ E : Set Film,MeasurableSet E→(∀ a : ℝ,shift a ⁻¹' E=ᵐ[Q] E)→Q E=0 ∨ Q E=1
  short : shortMovie Q τ = telegraph.map (restrictFilm τ)
  correlated : nonproduct Q k c
  signedPalm : ∀ (l r : ℕ) (I : Finset (Fin (l+r))) (E : Fin (l+r) → Set ℝ),
    (∀ i,MeasurableSet (E i))→
    (I.card≤2*(k+1) ∨ ∃ b : Bool,∀ i∈I,(signedIx l i.val).1=b)→
    (2:ℝ≥0∞)*ENNReal.ofReal (wholeMean Q l r ((I : Set (Fin (l+r))).pi E))=
      ∏ i∈I,expLaw ((fun t : ℝ≥0=>(t:ℝ)) ⁻¹' E i)

end C195Palomar.Obs
