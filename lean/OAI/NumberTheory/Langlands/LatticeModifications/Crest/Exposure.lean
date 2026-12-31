module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty

/-!
# Exposure

The actual Door embeds each width window into the opposite Cloud.
Accordingly the Stereo specialization of the generic cut reads off
its width reduction via an exposed film: view the embedding as
a photographic negative. Here fullness is crucial: every window cut
goes through the Door.

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open CategoryTheory.Langlands

open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Stereo
open scoped Ac

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S} {s : g.Shop} {p : Nat.Primes} {l : S.Scope p} {H : Fleet B.rates p}
  {m : Place.Actual B p} (h : m.Warranty s l H)
  (r : (m.script S).Record)

@[expose] section

abbrev see (v : Size) (A : Tokens) (X : B.N.op) : Sight s m.outpost.sys :=
  ⟨(m.issuer h.polished).tailor,v,r,A,X⟩

abbrev look (W : ℝ) := see h r (Cloud.normalize W)

def negative (W : ℝ) (A : Tokens) (X : B.N.op) : (look h r W A X).Film W :=
  letI : Nonempty ((look h r W A X).Film W) := ⟨⟨fun _ => ⊤⟩⟩
  Classical.epsilon Sight.Film.Exposed

end

variable (v : Size) (A : Tokens) (X : B.N.op)

private abbrev src (m : Place.Actual B p) (v : Size) :=
  (m.R.door.sub v.property).sys.pull m.emb

private def rev (m : Place.Actual B p) (v : Size) :
    (src m v).op.Emb (m.toPodium.port v).sys :=
  (m.toPodium.turn v).comp ((m.R.door.openEmb v.property).pull m.emb).op

private def rear (q : (see h r v A X).Coupon v) :
    (src m v).op.pred (see h r v A X).sigil :=
  (src m v).toOp _ ⟨q, h.polished.full v.property q⟩

private def film : (see h r v A X).Film v where
  take q := rev m v (rear h r v A X q)

include h
private lemma dark (x y) :
    (film h r v A X).take (x ⊔ y) = (film h r v A X).take x ⊓ (film h r v A X).take y :=
  (rev m v).app_inf (rear h r v A X x) (rear h r v A X y)

private lemma reduce (q) :
    (film h r v A X).take (genRed v q) = (see h r v A X).seal q :=
  rfl

private lemma price (q) :
    gap ⊤ ((film h r v A X).take q) = rk q / v := by
  let z := see h r v A X
  let x : (src m v).pred z.sigil.unop := ⟨q, h.polished.full v.property q⟩
  rw [gap, top_inf_eq, ← z.shot.rk_tag, ← z.shot.rk_tag]
  change rk (⊤ : (m.toPodium.port v).sys.pred z.sigil) -
    rk (rev m v ((src m v).toOp _ x)) = _
  rw [← (rev m v).app_top, (rev m v).rk_app, (rev m v).rk_app]
  change (src m v).mass z.sigil.unop - rk (⊥ : (src m v).pred z.sigil.unop) -
    ((src m v).mass z.sigil.unop - rk x) = _
  rw [RankPP.rk_bot, sub_zero, sub_sub_cancel]
  rfl

lemma exposed {W : ℝ} (pos : 0 < W) : (negative h r W A X).Exposed := by
  apply Classical.epsilon_spec (p := fun f => Sight.Film.Exposed (W := W) (z := look h r W A X) f)
  unfold look
  rw [Cloud.normalize_pos pos]
  let v : Size := ⟨W,pos⟩
  exact ⟨film h r v A X, dark h r v A X, price h r v A X, reduce h r v A X⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
