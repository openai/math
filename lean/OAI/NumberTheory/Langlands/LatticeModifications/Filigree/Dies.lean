module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Consulate.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Consulate.Tender
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Scent
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.WaxZoom

/-!
Engraving joint stamps.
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

def lot (A : Badges) (u : Lift) (m : M) (j : ℕ) (b : ℚ) (w : Sigils) : B.Cuts S W w :=
  stamp (fun r : {r // s.Invite r b A} =>
    (s.solo r.1 A.face u m j b Unit).notices ()) w

def vault : Bank s where
  stamp x b w := s.lot w.forget x.2 x.1 (w.forget.slots.sup id) b w

lemma vault_eval (u m A z j b) (sl : A.slots = {j}) :
    s.vault.stamp (m,u) b (A.withZoom z) = s.lot A u m j b (A.withZoom z) := by
  dsimp [vault]
  rw [Badges.forget_withZoom,sl,Finset.sup_singleton]
  rfl

variable {s} [Serre.Available.{0}] [W.Attained] [W.Independent] {good : ∀ o : Outpost B, S.Scope o.p → Prop}

lemma struck (hs : s.Funded D H) (treaty : Treaty D good)
    (goodRow : ∀ r, good (s.o r) (s.l r))
    {I : Type} {U : UFrame I} {A : Badges} {z : I → Badge → ℕ}
    {j b r}
    (sl : A.slots = {j}) (pos : 0 < b)
    (on : Terrain.On U A.face A z) (mild : ∀ c ∈ A, c.exp < 1)
    (inv : s.Invite r b A) (u m) :
    (s.solo r A.face u m j b I).Redeems U z A
      (fun i => s.vault.stamp (m,u) b (A.withZoom (z i))) := by
  have := hs.finite
  simp only [vault_eval _ _ _ _ _ _ _ sl]
  refine stamp_redeems (p := fun r : {r // s.Invite r b A} =>
    s.solo r.1 A.face u m j b I) ?_ ?_ ?_ ⟨r,inv⟩
  · intro r
    apply treaty.valid (goodRow r)
    exact fundedGlow hs sl pos on mild r.2 u m
  · intro r r'
    obtain ⟨hub,t,φ,d⟩ := fundedDouble hs sl pos on mild r.2 r'.2 u m
    exact treaty.leads (goodRow r) (goodRow r') d
  · exact (fundedGlow hs sl pos on mild inv u m).nonempty

lemma engraved (hs : s.Funded D H) (treaty : Treaty D good)
    (goodRow : ∀ r, good (s.o r) (s.l r)) :
    Engraved s.vault := by
  have := hs.leg
  constructor
  intro r I U A j b y T z pos sl on mild inv branded pins
  rintro ⟨m,u⟩ mint n
  let t := s.shop r A.face u
  have pb := one_pos.trans (one_lt_slack u)
  obtain ⟨d,r1,r2⟩ := zoom_toll pb n
  filter_upwards [struck hs treaty goodRow sl pos on mild inv u m d,branded,pins]
    with i wage h pin
  let w := A.withZoom (z i)
  let x := s.vault.stamp (m,u) b w
  change Terrain.wax _ _ _ _ _ w _ _
  have ww : w.forget = A := Badges.forget_withZoom ..
  rw [scent (s.o r) mint j (T i) t w]
  · have zslow : mint.blot = zoom (s.slow r u m) (slack u) := by
      unfold mint Coffer.mint Gem.blot
      rw [show (s.coffer r).thrum.w u = _ from funext (hs.native r u)]
      rfl
    have arg : mint.onYear t j = some ((s.gem r).pose m) :=
      mint.bud_peak
    rw [arg,zslow, ← mul_div_cancel₀ (b : ℝ) pb.ne']
    apply zoom_wax _ _ _ _ _ pb _ r1 r2
    change Terrain.wax (s.o r) t (s.slow r u m) (some ((s.gem r).pose m)) (b / slack u)
      w d ((Mission.stationary (s.turn r) t).crossing.lift x ()) at wage
    rw [Mission.lift_stationary] at wage
    exact wage
  · intro k m
    rw [ww,sl,Finset.mem_singleton] at m
    subst k
    exact pin
  · rw [ww]
    intro c m
    exact (h.2 c m).1.trans (ite_eq_left m).symm
  · rw [ww]; exact fun c m => (h.2 c m).2

end Consulate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {D : Daylight S}
  {H : ∀ {p} (l : S.Scope p), Legend.Patch l}
  {good : ∀ o : Outpost B, S.Scope o.p → Prop}

theorem envoy (treaty : Treaty D good)
    (pay : ∀ o l, good o l → Bonded o D (H l) ∧ Abundant o D (H l)) :
    Envoy D H good := by
  intro W _ _ R M s row ready
  have := ready.countable
  obtain ⟨L⟩ := Auction.avail (M × Lift)
  exact ⟨_, _, Consulate.sale L ready (fun i => (pay _ _ (row i)).1)
    (Consulate.engraved ready treaty row) (fun i => (pay _ _ (row i)).2)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
