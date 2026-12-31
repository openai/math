module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GridBack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Rig.Dress
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Rack

/-!
# Seeded racks at the normalized grid
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
@[expose] public section

open Pairing HeckeLFunctions Align

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K]
variable {L : T.Level} {H : Harmonic L.ground.K} {n : ℕ} {ι J : Type}

open Wires.Denoms
variable [L.CoreScores] [L.Running]
variable [L.ground.LambdaRules] [L.arena.Top] [L.denoms.Laws]
variable (u : RayGrid L.ground (Context.free _ n) ι)

abbrev rigGame (L : T.Level) [L.CoreScores] : L.denoms.Rig :=
  ⟨B.pool, B.model, L.frame, L.score, (fun c => B.palette c.Pose), L.frame_good,
    (inferInstance : Scores.Play B.model L.score)⟩

def gridRack (H : Harmonic L.ground.K) (pick : J → ι) : L.Rack H n ι J :=
  ⟨gridBack L.denoms u, u.pose, pick⟩

theorem seed_grid (pick : J → ι) (hp : Rig.Screens L.denoms (u.pose ∘ pick)) :
    (gridRack u H pick).Seeded where
  back := valid_gridBack
  injective x y he := L.rigGame.screens_chart (Rig.ray_pos u) hp x y (congrFun he)
  separated {X x f a} hx hf he := by
    obtain ⟨g,hg,rfl⟩ := hf
    exact L.rigGame.separates u hp hg (m := fun i => X.sendEnd (x i)) hx (x := a) (congrFun he)
  seed {X} hx s hb hc := by
    have hw := lt_of_lt_of_eq hx X.size_tag.symm
    let m (x : s) i := X.sendEnd (x.val i)
    obtain ⟨f,hf,hs⟩ := L.rigGame.dress u hw m (fun x => hb x.property)
      (fun x y i => (show Commute (x.val i) (y.val i) from
        congrFun (hc _ x.property _ y.property) i).map X.sendEnd)
    exact ⟨f.comp X.sendEnd,⟨f,hf,rfl⟩,fun x hx => hs ⟨x,hx⟩⟩

def xGrid (G : Ground) : RayGrid G (Context.free _ 1) Unit where
  pose _ := 1
  normal := ⟨Context.coord _ (0 : Fin 1),fun _ => Context.eval_coord _ _⟩
  covers p := by
    change Fin 1 → G.Z at p
    refine ⟨(),p 0,funext fun i => ?_⟩
    rw [Pi.one_apply,one_mul,show i = (0 : Fin 1) from Subsingleton.elim ..]

abbrev xRack (H : Harmonic L.ground.K) := gridRack (xGrid _) H id

theorem seed_xRack : (xRack H).Seeded := seed_grid _ _ (Rig.screens_ray _)

lemma cash_xRack {X : L.Spool} {x : Op Unit X} :
    x ∈ (xRack H).cash X ↔ X.h.Strict X.h (KEnd.hom (x ())) := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (seed_xRack (H := H)).back.strict hy ()
  · intro hx
    exact ⟨_,(seed_xRack (H := H)).back.const (f := x ()) hx,funext (fun | () => rfl)⟩

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
