module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arriving
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz

/-!
# Static postings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter Topology AG Campaign

namespace Model
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {D : Setting R} {O : Layer S} {T : Trait S}
  (M : Model O T) (r : Reading D O) (t : unitBall F.K) (C : Scene S F)

def post : VDivR M.farm.param →ₗ[ℝ] Sticker D.plaques C.Strings where
  toFun d s x := M.read r t x s d
  map_add' _ _ := by funext s x; exact map_add ..
  map_smul' _ _ := by funext s x; exact map_smul ..

def accepts (L : EPicR M.special.gd) (ℓ : Lens C) : Prop :=
  0 < ℓ.b ∧ ∃ d, L = M.farm.hrz (-S.signed ℓ.w) + M.farm.cl d ∧
    ∀ s, M.post r t C d s = ℓ.V

lemma post_natural (d) : Sticker.Natural (M.post r t C d) :=
  fun s j x => DFunLike.congr_fun (M.read_smul r t x s j).symm d

variable {M r t C}

namespace Calibrated

lemma post (cal : M.Calibrated r t C) (s x) :
    ∃ a : M.farm.param.Touch, ∀ d, M.post r t C d s x =
      (-Real.log ‖t‖) * a.eval d := by
  obtain ⟨f,rfl⟩ := Scene.strings_surjective x
  obtain ⟨p,hp⟩ := (cal.unique f.pilot s).exists
  exact ⟨_, fun d => DFunLike.congr_fun (cal.read_spec f hp) d⟩

lemma of_pick_eq (cal : M.Calibrated r t C) (f : C.Framed) {s s'}
    (e : r.pick f.pilot.badge.inspector s = r.pick f.pilot.badge.inspector s') :
    M.read r t f.strings s = M.read r t f.strings s' := by
  obtain ⟨p,hp⟩ := (cal.unique f.pilot s).exists
  have hp' : M.Arrived r t f.pilot s' p :=
    ⟨(Reading.Arrived.param hp), (Reading.Arrived.data hp), by rw [← e]; exact hp.3⟩
  rw [cal.read_spec f hp,cal.read_spec f hp']
  rfl

lemma locally (cal : M.Calibrated r t C) (d x) :
    IsLocallyConstant (fun s => M.post r t C d s x) := by
  obtain ⟨f,rfl⟩ := Scene.strings_surjective x
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro s
  exact ⟨_, (r.lc f.pilot.badge.inspector _), rfl,
    fun _ h => DFunLike.congr_fun (cal.of_pick_eq f h) d⟩

end Calibrated

lemma accepts_steady [Nonempty D.Stone]
    (h : ∀ d, ∃ c, Sticker.Regular (M.post r t C d) C.ball c)
    {L ℓ} (k : M.accepts r t C L ℓ) : ∃ c, ℓ.Steady c := by
  obtain ⟨hpos,d,-,hv⟩ := k
  obtain ⟨c,g⟩ := h d
  obtain ⟨B,hB⟩ := g.bounded
  let s : D.Stone := Classical.ofNonempty
  refine ⟨c,hpos.le,⟨B,fun _ => ?_⟩,fun _ _ hy => ?_⟩
  · rw [← hv s]
    exact hB ..
  · rw [← hv s]
    exact g.plateau _ le_rfl _ _ _ hy

lemma accepts_trap
    (h : ∀ d s x c, 0 < c → Sampling.VG F.K c →
      C.Booklet (C.ball x c) (M.post r t C d s))
    {L ℓ} (k : M.accepts r t C L ℓ) (d) :
    ℓ.Trap (M.post r t C d) := by
  obtain ⟨-,e,-,hv⟩ := k
  apply Lens.trap
  intro s x c hc vg
  rw [← hv s]
  have hh := h (d-e) s x c hc vg
  rw [map_sub] at hh
  exact hh

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
