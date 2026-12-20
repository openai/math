module
public import OAI.NumberTheory.RankCircuits.Carillon.Even
public import OAI.NumberTheory.RankCircuits.Carillon.Bump
public import OAI.NumberTheory.RankCircuits.Marker.Slide

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Harp.Instrument
open NSA Igneous Sync Hearth Growth ScaleSeq Arena

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

open MatTrop

def hook (g : HGL Col ℝ) (i : Col) : Vec :=
  hmvec (htrans (hm g)) (hsingle i 1)

theorem hook_slide (i j : Col) (a : ℝˢ) (n : i ≠ j) :
    hook (slider i j a) i = hsingle i 1 + a • hsingle j 1 := by
  unfold hook
  rw [hm_slider n]
  standardize
  rw [Matrix.mulVec_single]
  funext z
  simp [Pi.single_apply,eq_comm]

theorem hook_slide_off (i j : Col) (a : ℝˢ) (n : i ≠ j)
    (l : Col) (h : l ≠ i) : hook (slider i j a) l = hsingle l 1 := by
  unfold hook
  rw [hm_slider n]
  standardize with h
  rw [Matrix.mulVec_single]
  funext z
  by_cases e : l=j
  · subst j; simp [h]
  simp [h,e]

theorem hook_dil (x : ScoreVec) (i) :
    hook (wide (dil x)) (markCol i) = hexp (x i / 2) • hsingle (markCol i) 1 := by
  rw [hook, ← pad_single,wide_trans_pad, ← pad_smul]
  congr 1
  standardize
  rw [Matrix.mulVec_single]
  funext z
  simp [SPD.mat_diagE,Pi.single_apply,eq_comm]

variable {D : Instrument E V} {P : Sync.Play V} {k : ℕˢ}
variable {r : Row} {t : ℝˢ} {Y : V.Pt} {s : Move} {g : HGL Col ℝ}

theorem AfterMove.coax (h : D.AfterMove P r t Y s g) (i) :
    D.coax r t (P s Y) i =ₐ[gS.v] D.pitchAt r t (hook g i) Y :=
  h.pitch (by trop)

theorem Resonant.damage_turn (h : D.Resonant P r t Y) {u}
    (m : Realizes s (wide u)) (a : Turn u) (o : FixedOff (pool k) u) :
    D.Damage k 0 Y (P s Y) r t where
  pen := (h.after m).pen
  rise := by rw [add_zero,one_mul]; trop only [h.turn m a]
  retired i hi := by
    have z := (h.after m).coax (markCol i)
    have e : hook (wide u) (markCol i) = hsingle (markCol i) 1 := by
      unfold hook
      rw [← pad_single,wide_trans_pad]
      congr 1
      have off := fun j => o i j (Or.inl hi)
      standardize with off
      rw [Matrix.mulVec_single]
      funext j
      simp [off,Matrix.one_apply,Pi.single_apply,eq_comm]
    rw [e] at z; exact z

/-- Tiny even for SYNC amplification. -/
@[trop_unfold] abbrev chimeToll := ((Q 500)^900)⁻¹

namespace EvenTone

theorem damage (h : D.EvenTone P k r t Y) (mg : Realizes s g)
    (b : IPred Marker)
    (live : ∀ i, i ∈ b → i ∈ pool k)
    (small : (hcard (ISub b) : ℝˢ) ≤ outer)
    (fix : ∀ j, (∀ i, i ∈ b → j ≠ markCol i) → hook g j = hsingle j 1)
    (gain : ∀ i, i ∈ b →
      D.pitchAt r t (hook g (markCol i)) Y ≤ₐ[gS.v] Q 420 * D.rateAt r t Y) :
    D.Damage k chimeToll Y (P s Y) r t := by
  have a := h.after mg
  have off (j) (n : ∀ i, i ∈ b → j ≠ markCol i) :
      D.coax r t (P s Y) j =ₐ[gS.v] D.coax r t Y j := by
    have z := a.coax j
    rw [fix j n] at z
    exact z
  refine ⟨?_,a.pen,fun i p => off _ (fun j e eq => p ((markCol_inj.mp eq) ▸ live _ e))⟩
  have z := a.trace.sub_sparse h.tune.trace b (Q 420 * D.rateAt r t Y)
    (fun i hi => by trop only [a.coax (markCol i),gain _ hi])
    (fun j n => by trop only [off j n])
  xtrop only [z,small]

private def support (x : ScoreVec) : IPred Marker := ★(fun i => x i ≠ 0)

theorem damage_dil (h : D.EvenTone P k r t Y)
    {x} (mx : Realizes s (wide (dil x))) (ok : ScoreOK k outer x) :
    D.Damage k chimeToll Y (P s Y) r t := by
  have mem (i) : i ∈ support x ↔ x i ≠ 0 := by unfold support; standardize; rfl
  have live (i) (p : i ∈ support x) : i ∈ pool k := by
    by_contra n; exact (mem i).mp p (ok.2.2.1 _ n)
  refine h.damage mx (support x) live ?_ ?_ ?_
  · rw [show (hcard (ISub (support x)):ℝˢ) = voice x by unfold support; standardize; rfl]
    exact ok.1
  · intro j n
    rcases col_cases j with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · have z : x i = 0 := by by_contra e; exact n i ((mem i).mpr e) rfl
      rw [hook_dil,z]
      standardize; simp
    exact wide_trans_bit ..
  intro i p
  rw [hook_dil]
  have a := ok.exp i
  have b := h.live_le (live i p)
  unfold coax at b
  xtrop only [a,b,h.tune.scale (x:=hsingle (markCol i) 1) (by trop)
    (a:=hexp (x i / 2)) (by trop)]

theorem damage_slide (h : D.EvenTone P k r t Y) {i j a}
    (ms : Realizes s (slider (markCol i) j a))
    (hi : i ∈ pool k) (ne : markCol i ≠ j)
    (small : |a| ≤ (hsqrt m)⁻¹) :
    D.Damage k chimeToll Y (P s Y) r t := by
  let b : IPred Marker := ★(fun l => l = i)
  have mem (l) : l ∈ b ↔ l = i := by unfold b; standardize; rfl
  refine h.damage ms b (by simpa [mem]) ?_ ?_ ?_
  · rw [show (hcard (ISub b):ℝˢ) = 1 by unfold b; standardize; simp]
    trop
  · exact fun l n => hook_slide_off _ _ _ ne _ (n i ((mem i).mpr rfl))
  intro l p
  rw [(mem l).mp p, hook_slide _ _ _ ne]
  xtrop only [h.bent_le hi j small]

end EvenTone
end Harp.Instrument
end OAI.NumberTheory.RankCircuits
