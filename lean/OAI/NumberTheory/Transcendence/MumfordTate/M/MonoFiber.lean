module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoStation
public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineTarget
public import OAI.NumberTheory.Transcendence.Geo.Kahler.BettiLefschetz
public import OAI.NumberTheory.Transcendence.Geo.PD.SupportGauge
public import OAI.NumberTheory.Transcendence.Geo.Betti.FinitePt
import OAI.NumberTheory.Transcendence.Geo.Betti.CupFlip
import OAI.NumberTheory.Transcendence.Geo.PD.An
import OAI.NumberTheory.Transcendence.Geo.An.Proper

/-!
# Fiber geometry

Cohomology properties at a station: finiteness, rich ambient
restrictions, nonsingular middle pairing, gauge action.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily

open Betti Function

variable {F : Farm} {G : TameFamily F} {k : Type} [Field k] {s : k →+* ℂ}
    {K : Cube (Fin F.n) ⥤ SchFT k} {a : G.good}

namespace Station

variable (z : Station s K a) (B : G.Host s)

lemma connected : ConnectedSpace (z.Y.pt (Sp.pt s)) := by
  have := G.connected a
  exact (z.homeo.homeomorph _).symm.surjective.connectedSpace
    (Homeomorph.continuous _)

lemma compact : CompactSpace (z.Y.pt (Sp.pt s)) := by
  have := z.proper
  exact z.Y.π.compactSpace_an _

lemma pureDim : Analytic.PureDim (z.Y.pt (Sp.pt s)) F.r := by
  have := z.smooth
  exact fun x => z.dim _ ▸ z.Y.π.hasDim_an x

lemma pull_low {i : ℤ} (hi : i < F.r) :
    Surjective (pullH ℚ ((z.arrow B).an (Sp.pt s)) i) := by
  intro y
  obtain ⟨y,rfl⟩ := (z.abs_bijective ℚ i).2 y
  obtain ⟨x,rfl⟩ := (G.low a hi).2 y
  exact ⟨_, z.pull_abs B ℚ i x⟩

lemma richImage (hr : RichRestriction) : RichImage s (z.arrow B) F.r := by
  obtain ⟨ι,_,e,he⟩ := z.projective_map B
  exact hr s _ e F.r z.smooth z.dim he

include z B

lemma rich (hr : RichRestriction) : G.Rich ℚ a := by
  intro y hy h
  apply (z.abs_bijective ℚ F.r).1
  rw [map_zero]
  apply (z.richImage B hr).middle (z.pull_low B (by omega))
  · obtain ⟨w,rfl⟩ := (exact_pullH_δH ℚ _ F.up y).mp hy
    exact ⟨_, z.pull_abs B ℚ F.r w⟩
  · rintro _ ⟨z',rfl⟩
    obtain ⟨x,rfl⟩ := (B.abs_bijective ℚ F.r).2 z'
    rw [z.pull_abs, cupH_comm, abs, ← pullH_cupH,
      h _ ((exact_pullH_δH ℚ _ F.up _).mpr ⟨x,rfl⟩), map_zero, smul_zero]

lemma nonzero (hr : RichRestriction) :
    ∃ x, pullH ℚ (subVal (G.Y a)) F.top x ≠ 0 := by
  have := z.connected
  obtain ⟨w,hw⟩ := (z.richImage B hr).top inferInstance
  obtain ⟨x,rfl⟩ := (B.abs_bijective ℚ F.top).2 w
  rw [z.pull_abs] at hw
  exact ⟨x, mt (fun e => by rw [e,map_zero]) hw⟩

omit B

variable [AnRegular]

lemma regular : G.Regular a :=
  G.regular ((z.Y.bettiRegular _).homeomorph (z.homeo.homeomorph _))
    ((z.frame.panel.D.bettiRegular _).homeomorph ((z.frame.bd_homeo z.eqn).homeomorph _))

variable [Poincare] (R : Type) [Field R]

lemma nonsingular : G.Nonsingular R a := by
  have := z.compact
  have t := isInverse_compact R (z.Y.bettiRegular _) z.pureDim
    (z.Y.mvFinite _) F.middle
  intro y h
  apply (z.abs_bijective R F.r).1
  rw [map_zero]
  apply t.bijective_right.1
  rw [map_zero]
  ext x
  obtain ⟨x,rfl⟩ := (z.abs_bijective R F.r).2 x
  simp only [LinearMap.flip_apply,LinearMap.compr₂_apply,LinearMap.zero_apply,
    abs,← pullH_cupH,h,map_zero]

lemma bij_scale (x : cohom R G.total F.top)
    (hx : pullH R (subVal (G.Y a)) F.top x ≠ 0) :
    Bijective (G.scale R x a) := by
  have := z.connected
  have := z.compact
  let t := compactTrace R (z.Y.pt (Sp.pt s)) F.r ∘ₗ z.abs R F.top
  have b : Bijective t :=
    (compactTrace_bijective R (z.Y.bettiRegular _) z.pureDim).comp (z.abs_bijective R F.top)
  apply (b.of_comp_iff' _).mp
  have e (r) : t (G.scale R x a r) = r * t (pullH R (subVal (G.Y a)) F.top x) := by
    rw [scale,LinearMap.toSpanSingleton_apply,map_smul,smul_eq_mul]
  rw [show t ∘ G.scale R x a = _ from funext e]
  exact mulRight_bijective₀ _ ((map_ne_zero_iff t b.1).mpr hx)

end Station

/-! ### Dials and base change -/

open Cell

variable [HBFinite]

lemma gap (G : TameFamily F) (R : Type) [Field R] [Algebra ℚ R] (v : F.Vanish) :
    HGap R F.r F.d G.packet.marked := by
  have ss (i : ℤ) (h : F.r ≤ i) :
      Subsingleton (cohom R ((F.X.openSub F.W).pt ratCx) i) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    induction x using (isBaseChange_extendH_pt ℚ R _ _ i).inductionOn with
    | tmul x => rw [(v i h).elim x 0,map_zero]
    | add _ _ t u => rw [t,u,add_zero]
    | smul _ _ t => rw [t,smul_zero]
  have hh : HGap R F.r F.d ((F.X.openSub F.W).pt ratCx) :=
    ⟨F.up,ss _ le_rfl,ss _ (by have := F.up; omega)⟩
  have hh' := hh.transfer (G.locOut F.W) (fun i => (G.locOut_bijective R F.W_le_U i).2)
  let e := (G.partLocus F.W).symm
  exact hh'.transfer ⟨e,e.continuous⟩ (fun i => (pullH_bijective _ _ e.isHomeomorph i).2)

variable (z : Station s K a) (B : G.Host s)

include z B in
lemma Station.dials [AnRegular] [Poincare]
    (hr : RichRestriction) (v : F.Vanish) :
    ∃ d : G.Dial ℚ, ∃ f : G.Dial ℂ, d.Up f := by
  obtain ⟨x,hx⟩ := z.nonzero B hr
  refine ⟨⟨G.gap ℚ v,x,G.bij_all (z.bij_scale ℚ x hx)⟩,⟨G.gap ℂ v,
    extendH ℚ ℂ _ _ x,G.bij_all (z.bij_scale ℂ _ ?_)⟩,rfl⟩
  rw [← extendH_pullH]
  exact (map_ne_zero_iff _ (extendH_injective ..)).mpr hx

include z B in
lemma Station.finite : Module.Finite ℚ (G.Van ℚ a) :=
  Module.Finite.equiv (pairB _ _ _ _ ≪≫ₗ
    (LinearEquiv.ofBijective _ (z.view_bijective B ℚ)).symm)

lemma bc_env (G : TameFamily F) : IsBaseChange ℂ (G.castEnv ℚ ℂ) :=
  isBaseChange_extendH_pt ℚ ℂ _ _ _

include z B in
lemma Station.bc_van : IsBaseChange ℂ (G.castVan ℚ ℂ a) := by
  have h : IsBaseChange ℂ (relExtendH ℚ ℂ ((z.arrow B).an (Sp.pt s)) F.d) :=
    (IsBaseChange.iff_of_equiv_comm (pairB ..) (pairB ..)
      (LinearMap.ext fun x => (pairB_castB _ _ _ _ x).symm)).mp (Cell.isBaseChange_castB ..)
  exact (IsBaseChange.iff_of_equiv_comm
    (LinearEquiv.ofBijective _ (z.view_bijective B ℚ))
    (LinearEquiv.ofBijective _ (z.view_bijective B ℂ))
    (LinearMap.ext fun x => (z.view_castVan B ℚ ℂ x).symm)).mpr h

/-! ### Gauges -/

section

omit [HBFinite]

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℂ M] [Module ℂ N]
    {ι : M →ₗ[ℂ] N}

def mimic (h : Bijective ι) (f : N →ₗ[ℂ] N) : M →ₗ[ℂ] M :=
  (LinearEquiv.ofBijective _ h).symm.toLinearMap ∘ₗ f ∘ₗ ι

lemma mimic_spec (h : Bijective ι) (f : N →ₗ[ℂ] N) (x) :
    ι (mimic h f x) = f (ι x) :=
  (LinearEquiv.ofBijective _ h).apply_symm_apply _

lemma mimic_bijective (h : Bijective ι) {f : N →ₗ[ℂ] N} (hf : Bijective f) :
    Bijective (mimic h f) :=
  (LinearEquiv.ofBijective _ h).symm.bijective.comp (hf.comp h)

end

variable (g : Gauge s)

namespace Host

def envAct : Module.End ℂ (G.Env ℂ) :=
  mimic (B.abs_bijective ℂ F.d) (g.ordinary _ _)

lemma abs_envAct (x) :
    B.abs ℂ F.d (B.envAct g x) = g.ordinary _ _ (B.abs ℂ F.d x) :=
  mimic_spec ..

lemma envAct_rat (g : Gauge (algebraMap ℚ ℂ)) (x) :
    G.hostRat.envAct g x = g.ordinary G.S F.d x := by
  have h := G.hostRat.abs_envAct g x
  rw [abs_rat] at h
  exact h

end Host

namespace Station

def vanAct : Module.End ℂ (G.Van ℂ a) :=
  mimic (z.view_bijective B ℂ) (g.relative _ _)

lemma view_vanAct (e) :
    z.view B ℂ (z.vanAct B g e) = g.relative _ _ (z.view B ℂ e) :=
  mimic_spec ..

lemma vanAct_bijective : Bijective (z.vanAct B g) :=
  mimic_bijective _ (g.bijective_relative ..)

def inpAct : Module.End ℂ (G.Inp ℂ a) :=
  mimic (z.edge_bijective ℂ) (g.relative _ _)

lemma edge_inpAct (c) :
    z.edge ℂ (z.inpAct g c) = g.relative _ _ (z.edge ℂ c) :=
  mimic_spec ..

lemma save_act (e) :
    G.save ℂ a (z.vanAct B g e) = B.envAct g (G.save ℂ a e) := by
  apply (B.abs_bijective ℂ F.d).1
  rw [B.abs_envAct,z.abs_save,z.abs_save,z.view_vanAct,g.ordinary_π]

lemma send_act (c) :
    G.send ℂ a (z.inpAct g c) = z.vanAct B g (G.send ℂ a c) := by
  apply (z.view_bijective B ℂ).1
  rw [view_vanAct,view_send,view_send,edge_inpAct,g.relative_δ,g.ordinary_π]

variable (d : G.Dial ℂ)

lemma access_act (e) :
    z.access d (z.vanAct B g e) = g.ordinary _ _ (z.access d e) := by
  apply ((B.piece_gap ℂ d).δ_bijective ((z.arrowPiece B F.W).an (Sp.pt s))).1
  rw [← g.relative_δ,δ_access,δ_access,view_vanAct,g.relative_pull (z.arrowPiece_inc B F.W)]

lemma pair_act [AnRegular] [Poincare] [KunB] (c e) :
    d.pair a (z.inpAct g c) (z.vanAct B g e) = g.chi ^ F.r * d.pair a c e := by
  have := z.connected
  have := z.proper
  have := z.smooth
  have p := z.pdPair.toTruePair.supportPair (Sp.pt s)
  rw [Dial.pair_def,Dial.pair_def,← smul_eq_mul,← map_smul]
  apply congrArg (d.log a)
  apply (z.abs_bijective ℂ F.top).1
  rw [map_smul,← BaseGauge.ordinary_top g.chi_ne_zero z.dim,
    z.abs_pairTop p z.regular,z.abs_pairTop p z.regular,
    g.ordinary_π,BaseGauge.relative_supportCup g.chi_ne_zero z.pdPair,
    edge_inpAct,access_act]

end Station

end OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily
