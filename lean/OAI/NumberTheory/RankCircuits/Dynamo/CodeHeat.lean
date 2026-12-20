module
public import OAI.NumberTheory.RankCircuits.Dynamo.Code
public import OAI.NumberTheory.RankCircuits.Hearth.Mean

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth ScaleSeq Igneous Dynamo Hearth Harp Arena
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {E : EC.Env} {V : A.Obj} (D : Instrument E V)
variable {I : NSA.Obj}

scoped instance : topS.Small Row := ⟨inferInstance, by trop [row_card_bound]⟩
scoped instance : topS.Small Marker := Scale.small_hFin (by trop)

open Classical

private theorem codeChord
    (u : I → Rod E) (cu : Code u)
    (q : I → ℝˢ) (hq : ∀ i, (master E)⁻¹ ^ 2 ≤ q i)
    (hq' : IsInternal q := by is_internal) :
    Code (fun i => D.dense (chord (u i) (q i) (hq i))) := by
  obtain ⟨q,rfl⟩ := hq'
  have c : Code (fun i (j : Rung E) => EmitAt E (q i) 0 (hval j)) := by
    apply code_pi; exact encodeTest _
  code_via [cu,c,encodeRes (fun i => (4 * octaveTotal E (q i) 0)⁻¹)
    (fun i => volume_mod (hq i) (topAudible 0))]
  intro i j vu emit t
  rw [dense,band_chord,band_chord,vu,t]
  suffices (fun k => D.dense (partChord (u j) (q i) k)) =
      (fun k => D.dense (partChord (u j) (q j) k)) by
    unfold dense at this; rw [this]
  funext k
  have : EmitAt E (q i) 0 (hval k) = EmitAt E (q j) 0 (hval k) := congrFun emit k
  simp only [dense,band_partChord,this]

open Stencil

private theorem codeStem (r : I → Row) (t : I → ℝˢ)
    (s : I → Stencil) (c : Code s)
    (hr : IsInternal r := by is_internal)
    (ht : IsInternal t := by is_internal)
    (hs : IsInternal s := by is_internal) :
    Code (fun i => D.dense (stem E (r i) (t i) (s i))) := by
  obtain ⟨r,rfl⟩ := hr; obtain ⟨t,rfl⟩ := ht; obtain ⟨s,rfl⟩ := hs
  unfold stem
  refine codeChord _ _ ?_ _ _
  code_via [encodeSmall (fun i => r i),c]
  intro i j a b; rw [a,b]

theorem codeCold (r : I → Row) (t : I → ℝˢ)
    (hr : IsInternal r := by is_internal)
    (ht : IsInternal t := by is_internal) :
    Code (fun i => D.dense (j E (r i) (t i))) := by
  obtain ⟨r,rfl⟩ := hr; obtain ⟨t,rfl⟩ := ht
  have k (s : Col → Stencil) (hs : IsInternal s) :
      Code (fun i m => D.dense (stem E (r i) (t i) (s m))) := by
    obtain ⟨s,rfl⟩ := hs
    apply code_pi
    refine codeStem _ _ _ _ ?_
    code_via [encodeSmall (fun i : I ×ᵢ Col => isnd i)]
    intro i j a; rw [a]
  simp only [j,bank,dense,band_scale,band_add,band_sum]
  code_via [k axis (by is_internal),k extra (by is_internal)]
  intro i j a b; unfold dense at a b; rw [a,b]

private theorem codeIgn (r : I → Row) (t : I → ℝˢ)
    (hr : IsInternal r := by is_internal)
    (ht : IsInternal t := by is_internal) :
    Code (fun i => D.dense (ign E (r i) (t i))) := by
  code_via [encodeSmall r hr,D.codeCold r t hr ht]
  intro i j a b
  simp only [ign,dense,band_add]; unfold dense at b; rw [b,a]

theorem codeFire : Code D.fire := by
  code_via [encodeTest Fuel.Multiple,
    D.codeIgn Fuel.firstRow Fuel.firstTime,D.codeIgn Fuel.lastRow Fuel.lastTime]
  intro i j a b c
  simp only [fire,dense,Fuel.fire,band_total]
  simp only [Fuel.total,Fuel.fold]
  unfold dense at b c
  simp only [a,b,c]

theorem codePulseCost (r : I → Row) (t : I → ℝˢ) (k : I → Marker)
    (hr : IsInternal r := by is_internal)
    (ht : IsInternal t := by is_internal)
    (hk : IsInternal k := by is_internal) :
    Code (fun i => D.cost (.pulse (r i) (t i) (k i))) := by
  obtain ⟨k,rfl⟩ := hk
  have c : Code (fun i => physical (hsingle (markCol (k i)) 1)) := by
    code_via [encodeSmall (fun i => k i)]
    intro i j e; rw [e]
  code_via [encodeSmall r hr,D.codeCold r t hr ht,D.codeStem r t _ c hr ht]
  intro i j a b c
  simp only [cost_pulse,flash,axial,dense,band_add,band_scale]
  unfold dense at b c
  rw [c,b,a]

end OAI.NumberTheory.RankCircuits.Harp.Instrument
