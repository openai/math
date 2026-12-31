module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.PanoramaAPI
public import OAI.NumberTheory.Langlands.SingularAPI
public import OAI.NumberTheory.Langlands.TangentAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Palette.Palette
import OAI.NumberTheory.Langlands.Portrait.PortraitTensor
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Supplying tangent flags

Physical vocalist supplies a wand; hence Master implies PanoramaAPI.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open CategoryTheory.Langlands Langlands

open scoped Langlands.Ac
open Mesh Langlands.EN

private theorem push_tensor {L M N Z : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    [CompleteLattice N] [Ranked N] [CutOK N]
    [CompleteLattice Z] [Ranked Z] [CutOK Z]
    (P : IndepPair L M N) (f : RankHom N Z) (hf : f.scale = 1) :
    ∃ Q : IndepPair L M Z, ∀ a b t, (Q.tensor2 a b).ge t = f ((P.tensor2 a b).ge t) := by
  let Q : IndepPair L M Z :=
    ⟨f.toBoundedLatticeHom.comp P.left, f.toBoundedLatticeHom.comp P.right, fun a b => by
      change rk (f (P.left a) ⊓ f (P.right b)) = _
      rw [← map_inf, f.rk_apply, hf, one_mul, P.rk_inf]⟩
  refine ⟨Q, fun a b t => ?_⟩
  rw [← f.ge_mapScore, IndepPair.toScore_tensor2, IndepPair.toScore_tensor2,
    IndepPair.tensor, IndepPair.tensor, f.mapScore_add]
  rfl

private theorem bridge_tensor {C : Ac.{0}} [Abel C] [Tensor C] [Measured C]
    [TensorMeasured C] [LengthComplete C]
    {A B Z : C} (e : IsoA (A ⊗ₒ B) Z) :
    ∃ Q : IndepPair (Sb A) (Sb B) (Sb Z),
      ∀ a b t, (Q.tensor2 a b).ge t = e.hom.push ((a.tensor b).ge t) := by
  let f : RankHom (Sb (A ⊗ₒ B)) (Sb Z) := {
    toFun := e.sub
    map_bot' := map_bot _
    map_top' := map_top _
    map_sup' := map_sup e.sub
    map_inf' := map_inf e.sub
    scale := 1
    scale_nonneg := zero_le_one
    rk_apply' S := (len C).sb_push_monic e.hom_monic S |>.trans (one_mul _).symm
  }
  exact push_tensor (Sb.pair A B) f rfl

variable [GenericKit.{0}] [VelocityKit.{0}] [ResidueKit.{0}] [BT.AptAPI.{0}] [TangentAPI.{0,0}]
variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {q : Vocalist R p C} (h : q.Valid)
  {X : Type} {u v w : Riff q.geo X}

attribute [local instance] BT.Flat.cat

private def crayon {A : FB C} (d : Portrait (q.vocal.draw u.b) A) (h : q.Valid) :
    Crayon u.b (Sb (res C A)) where
  log x := d.resid.log (q.vocal.draw x)
  law x := by rw [d.resid.good.law, h.vocal.disp, dist_comm u.b]
  lip x y := (d.resid.good.d2_le ..).trans_eq ((h.vocal.isometry _).dist_eq ..)
  radial x _ ht ht' := by
    rw [(h.vocal.isometry _).interp]
    exact Score2.toScore_injective (d.resid.good.log_interp _ ht ht')
  lim x y := by
    rw [Score2.dist_eq]
    simpa only [← (h.vocal.isometry _).interp, (h.vocal.isometry _).dist_eq] using
      d.resid.good.d2_lim (q.vocal.draw x) (q.vocal.draw y)
  slope x ξ := by
    have e := (d.resid.good.busemann (q.vocal.draw x)
      ((q.rep.base _).velocity (q.vocal.score ξ))).neg
    rw [h.vocal.ray, neg_neg] at e
    simpa only [Rates.beta, Score2.pairing_eq, neg_div, ← (h.vocal.isometry _).interp,
      h.vocal.velocity_busemann] using e

private def plate (h : q.Valid) (u : Riff q.geo X)
    {A : FB C} (d : Portrait (q.vocal.draw u.b) A) : Plate u where
  L := Sb (res C A)
  c := crayon d h

private theorem mix [BFSingAPI C] {A B D : FB C}
    (d : Portrait (q.vocal.draw u.b) A)
    (e : Portrait (q.vocal.draw v.b) B)
    (f : Portrait (q.vocal.draw w.b) D)
    (hs : u.song + v.song = w.song) :
    ∃ P : IndepPair (plate h u d).L (plate h v e).L (plate h w f).L,
      ∀ i, P.tensor2 ((plate h u d).light i) ((plate h v e).light i) =
        (plate h w f).light i := by
  rw [← Riff.song_tens, Riff.song_eq] at hs
  obtain ⟨g, hg, hb⟩ := hs
  let r := (q.rep.fiber.tensIso u.lab v.lab).trans (q.rep.fiber.gate g)
  have hp (x : State q.geo u.lab) (y : State q.geo v.lab) :
      CForm.reframe r ((q.vocal.draw x).tensor (q.vocal.draw y)).val =
        (q.vocal.draw (push g (x ⊗ₑ y))).val := by
    obtain ⟨h₁,h₂⟩ := (CForm.reframe_eq _).mp (h.vocal.tens x y).symm
    obtain ⟨h₃,h₄⟩ := (CForm.reframe_eq _).mp (h.vocal.gate g (x ⊗ₑ y)).symm
    exact (CForm.reframe_eq _).mpr ⟨h₁.seq h₃, h₄.seq h₂⟩
  have hc : CForm.reframe r ((q.vocal.draw u.b).tensor (q.vocal.draw v.b)).val =
      (q.vocal.draw w.b).val := by rw [hp, ← hg]; rfl
  let j := (d.tensor e).bridge f r hc
  obtain ⟨P,hP⟩ := bridge_tensor (((res C).mul A B).trans ((res C).iso j))
  refine ⟨P, fun i => ?_⟩
  let x := (u.beam i).dir.ray u.b 1
  let y := (v.beam i).dir.ray v.b 1
  let z := (w.beam i).dir.ray w.b 1
  have he : z = push g (x ⊗ₑ y) := by
    unfold x y z
    rw [← hg, ← RayBeam.dir_ray_tens _ _ _ _ zero_le_one]
    exact RayBeam.dir_ray_map _ _ _ (Isometry.of_dist_eq fun _ _ => dist_push ..)
      (fun _ _ => hb i _) _ zero_le_one
  have he' : CForm.reframe r ((q.vocal.draw x).tensor (q.vocal.draw y)).val =
      (q.vocal.draw z).val := by rw [hp, he]
  change P.tensor2 (d.resid.log (q.vocal.draw x)) (e.resid.log (q.vocal.draw y)) =
    f.resid.log (q.vocal.draw z)
  apply Score2.toScore_injective
  apply Score.ext
  funext t
  rw [hP, ← Portrait.ge_bridge (d.tensor e) f r hc he', Portrait.ge_tensor,
    ← Mor.seq_push]
  rfl

private theorem paint [BFSingAPI C] (h : q.Valid) (u : Riff q.geo X)
    {A : FB C} (d : Portrait (q.vocal.draw u.b) A) :
    ∃ W : Wand q.geo X, W.p u = plate h u d := by
  classical
  choose obj d₀ using fun v : Riff q.geo X =>
    Portrait.exists_iff.mpr (h.realized v.b)
  let f : (v : Riff q.geo X) → Σ B, Portrait (q.vocal.draw v.b) B :=
    fun v => ⟨obj v, (d₀ v).some⟩
  let g := Function.update f u ⟨A,d⟩
  refine ⟨⟨fun v => plate h v (g v).2, fun _ _ _ => mix h _ _ _⟩, ?_⟩
  change plate h u (g u).2 = _
  rw [show g u = ⟨A,d⟩ from Function.update_self ..]

theorem Master.panorama (hm : Master)
    (sing : ∀ (C : Ac.{0}) [Abel C] [TauDepth C], BFSingAPI C) :
    PanoramaAPI := by
  intro I _ g ε hε
  filter_upwards [hm I g ε hε] with μ hμ
  obtain ⟨a, ha, ha', h⟩ := hμ
  refine ⟨a, ha, ha', fun B => ?_⟩
  filter_upwards [h B] with m hm
  intro K R p C _ _ _ _ _ _ _ _ q hq X _ n L P u hL hP hx A d s hs
  have := sing C
  obtain ⟨W, e⟩ := paint hq u d
  have j := hm W hL hP hx hs
  rw [e] at j
  simp_rw [← d.ge_velocity, hq.vocal.ray]
  exact j

end OAI.NumberTheory.Langlands.LatticeModifications.Palette
