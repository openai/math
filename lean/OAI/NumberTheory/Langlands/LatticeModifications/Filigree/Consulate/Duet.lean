module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Consulate.Register

/-!
Two-row point-pulse through the unary palette.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open _root_.Filter Supply KH Notary

namespace Consulate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N} {Rows M : Type}
  (s : Consulate S W Rows M) {D : Daylight S}
  {H : ∀ r, Legend.Patch (s.l r)}

def slow (r) (u : Lift) (m : M) :=
  (s.gem r).blot m (S.clock.speed (s.hue u))

omit [VelocityKit] in
def solo (s : Consulate S W Rows M) (r : Rows) (f : Face) (u : Lift) (m : M) (j : ℕ) (b : ℚ) (I : Type) :
    Claim S (fun _ : I => W) where
  o := s.o r
  l := s.l r
  y _ := (s.rise r).y ()
  j := j
  run := s.run I r f u
  limit := s.shop r f u
  fleck := ⟨s.slow r u m, fun _ => some ((s.gem r).pose m)⟩
  u := b / slack u

variable {s}

lemma Funded.crux (hs : s.Funded D H) (r u) :
    let w := S.clock.speed (s.hue u)
    S.clock.Native (s.o r).p (((s.rise r).y ()).order false) w ∧
    ∀ i, (slack u)⁻¹ ≤ w i := by
  have stiff := (s.coffer r).thrum.stiff u
  have n := stiff.native
  have pos := one_pos.trans (one_lt_slack u)
  dsimp
  have lo i : (slack u)⁻¹ ≤ S.clock.speed (s.hue u) i := by
    rw [← one_div, div_le_iff₀' pos, ← hs.native r u i]
    exact stiff.one_le i
  refine ⟨⟨fun i => (inv_pos_of_pos pos).trans_le (lo i), ?_, ?_⟩, lo⟩
  · refine n.pairwise.imp ?_
    intro i j x
    rw [hs.native, hs.native] at x
    exact lt_of_mul_lt_mul_left x pos.le
  · intro i j
    have x := n.ratio i j
    rw [hs.native, hs.native, mul_left_comm _ (slack u)] at x
    exact lt_of_mul_lt_mul_left x pos.le

variable {I : Type} {U : UFrame I} {A : Badges} {z : I → Badge → ℕ}
  {j : ℕ} {b : ℚ} {r r' : Rows}
  (hs : s.Funded D H)

include hs

lemma fundedGlow (sl : A.slots = {j}) (pos : 0 < b)
    (on : Terrain.On U A.face A z) (mild : ∀ c ∈ A, c.exp < 1)
    (inv : s.Invite r b A) (u m) :
    (s.solo r A.face u m j b I).Glow D U z A := by
  obtain ⟨hot,C,⟨belt,color⟩,bound⟩ := inv
  have fit := hs.fits _ _ u hot A.face
  refine ⟨Eventually.of_forall (fun _ => Mission.valid_stationary ..), on.flight, ?_,fit⟩
  obtain ⟨x,hx,reads,d,pd,near⟩ := (hs.cut r).lit m
  obtain ⟨native,lo⟩ := hs.crux r u
  have pu := one_pos.trans (one_lt_slack u)
  refine ⟨D.aperture x C ((slack u)⁻¹) A, ?_, ?_⟩
  · let down := (s.run I r A.face u).down U
    refine ⟨fit.legal.climate (Eventually.of_forall (fun _ => rfl)),
      on.flight.reindex down,
      (hs.sound r).ordinary (), sl, mild, native, x,C,(slack u)⁻¹,
      ⟨reads,d,pd,Eventually.of_forall fun _ => ⟨(s.gem r).pose m,rfl,near⟩⟩,
      belt, ?_, inv_pos_of_pos pu, lo, le_rfl⟩
    intro c hc
    have mem : c.col ∈ A.face := Finset.mem_image_of_mem _ hc
    change s.swatch A.face u c.col ∈ C
    rw [swatch, ite_eq_left mem]
    exact color _ mem
  · have pb := Rat.cast_pos (K := ℝ) |>.mpr pos
    refine ⟨div_pos pb pu, ?_⟩
    have pr := Rat.cast_pos (K := ℝ) |>.mpr ((hs.sound r).pos C)
    have pq := pos_of_mul_pos_right (pb.trans_le bound) pr.le
    have rad := (hs.sound r).radius belt x hx
    push_cast at rad
    change (b : ℝ) / slack u < D.rate _ x C * (slack u)⁻¹ * qty A
    rw [mul_right_comm,div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right
      (bound.trans_lt (mul_lt_mul_of_pos_right (by linarith only [pr,rad]) pq))
      (inv_pos_of_pos pu)

lemma fundedVibrates {hub : Col} {t}
    {φ : Broadcast S B W (insert hub A.face) t}
    {u m} (hot : s.Hot r A.face)
    (j₀ : hub.1 = j) (eq : s.swatch A.face u hub = s.hue u)
    (hr : s.Hears r A.face u hub m φ) :
    (s.solo r A.face u m j b I).Vibrates U A hub (insert hub A.face) (fun _ => φ) := by
  have fit := hs.fits _ _ u hot (insert hub A.face)
  refine ⟨le_rfl,j₀,congrArg S.clock.speed eq,
    fit.legal.climate (Eventually.of_forall (fun _ => rfl)), ?_⟩
  have mem : j ∈ (insert hub A.face).slots :=
    j₀ ▸ Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
  obtain ⟨x,sx,lx,w,scr⟩ := hr
  refine ⟨fun _ => 1,mem,w,tendsto_const_nhds,Eventually.of_forall fun _ =>
    ⟨fun _ _ => x, scr, Eventually.of_forall fun _ =>
      ⟨congrArg some sx.symm, lx.trans ?_⟩⟩⟩
  rw [Blot.addr,map_one,inv_one,one_smul]
  rfl

lemma fundedDouble (sl : A.slots = {j}) (pos : 0 < b)
    (on : Terrain.On U A.face A z) (mild : ∀ c ∈ A, c.exp < 1)
    (inv : s.Invite r b A) (inv' : s.Invite r' b A) (u m) :
    ∃ (hub : Col) (t : Tuner) (φ : Broadcast S B W (insert hub A.face) t),
      Double D U z A hub (insert hub A.face) (fun _ => φ)
        (s.solo r A.face u m j b I) (s.solo r' A.face u m j b I) := by
  have eq : A.face.slots = {j} := by
    rw [Face.slots,Badges.face,Finset.image_image]
    exact sl
  obtain ⟨hub,e,hue,hy,hears⟩ := hs.low u eq inv.1 inv'.1
  obtain ⟨t,φ,h,h'⟩ := hears m
  refine ⟨hub,t,φ,fundedGlow hs sl pos on mild inv u m,
    fundedGlow hs sl pos on mild inv' u m,
    fundedVibrates hs inv.1 e hue h, fundedVibrates hs inv'.1 e hue h',
    hs.mask r r' m,rfl,?_⟩
  intro C w cs mild ow
  exact hy cs ow mild

end Consulate
end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
