/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Echo

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA hiding Solo
open Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP


section
variable (X : V.Pt) (r s : Row) (j k : Solo)

def bar (i : Duo) : RP.Rod V :=
  (D.cell X r s i j.duo, D.cell X r s i k.duo)

def rung (i : Solo) : RP.Rod V :=
  (D.dot X r s i j, D.dot X r s i k)

theorem bar_rung (i : Solo) : D.bar X r s j k i.duo = D.rung X r s j k i := by
  simp [bar,duo_cell,rung]

theorem bar_join (i l : Solo) {t} (a : 0 ≤ t) (b : t ≤ 1) :
    D.bar X r s j k (.mk i l t) = join (D.rung X r s j k i) (D.rung X r s j k l) (ρ t) := by
  simp [bar,cell,D.duoseg_mk _ _ _ _ a b,join,rung,dot]

end

@[legal] theorem legal_dot : Legal D.dot := by unfold dot; legal
@[legal] theorem legal_rung : Legal D.rung := by unfold rung; legal

namespace Plate
variable {D} {S X : V.Pt} {r s : Row} (p : D.Plate S X r s)
include p

theorem center_close (j k i) :
    Close fine (center (D.bar X r s j k i)) (D.cell X r s i (.mk j k (1/2))) := by
  unfold center mid bar
  simp only
  apply Close.trans _ (p.symm.swap _ i)
  have c := (p.swap i j.duo).seg (p.swap i k.duo) (show (0:𝕜) ≤ ρ (1/2) by rtrop) (by rtrop)
  unfold cell at c ⊢
  rw [D.duoseg_mk _ _ _ _ (by trop) (by trop),show (1/2:𝕜) = ρ (1/2) by xrtrop]
  simpa using c

theorem aligned_bar (j k i l) :
    Aligned (D.bar X r s j k i) (D.bar X r s j k l) where
  len_bound := p.distance_bound _ _ _ _
  base_bound := p.distance_bound _ _ _ _
  len := by
    simp only [bar]
    trop [p.vDist i j.duo k.duo, p.vDist l j.duo k.duo]
  base := by
    simp only [bar]
    trop [p.hDist i l j.duo,p.hDist i l k.duo]
  same := by
    change (D.cell X r s i j.duo).d (D.cell X r s l j.duo) =ₐ[fine] _
    trop [(p.center_close j k i).d (p.center_close j k l),
      p.hDist i l j.duo,p.hDist i l (.mk j k (1/2))]

theorem aligned (j k i l) :
    Aligned (D.rung X r s j k i) (D.rung X r s j k l) := by
  rw [← bar_rung, ← bar_rung]
  exact p.aligned_bar _ _ _ _

theorem curl_free (j k i l u) :
    cross (D.rung X r s j k i) (D.rung X r s j k l) =ₐ[sharp]
      cross (D.rung X r s j k i) (D.rung X r s j k u) -
      cross (D.rung X r s j k l) (D.rung X r s j k u) := by
  have h : Sheet (Set.range (D.bar X r s j k)) := by
    rintro _ ⟨i,rfl⟩ _ ⟨l,rfl⟩
    exact p.aligned_bar _ _ _ _
  exact h.circulation (fun t a b => ⟨_,D.bar_join X r s j k i l a b⟩)
    ⟨_,D.bar_rung X r s j k u⟩

theorem rail (j k) {t} (b : |t| ≤ horizon) {v} (a : On v) :
    Rail (D.charge (.one r t) v) (wa v) (wb v)
      (D.rung X r s j k (.mk t (prev v)))
      (D.rung X r s j k (.mk t v))
      (D.rung X r s j k (.mk t (nextSite v))) where
  sum := (weights a).2.2
  cut := by
    simp only [rung,dot,D.single_label _ _ b]
    exact D.cut _ _ a
  cut' := by
    simp only [rung,dot,D.single_label _ _ b]
    exact D.cut _ _ a
  left := p.aligned _ _ _ _
  right := p.aligned _ _ _ _

end Plate
end OAI.NumberTheory.RankCircuits.Harp.Instrument
