module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lucent.Exhibit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Flare
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-! # Descending paid shadow edges on a single yaw -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open PIT DG _root_.CategoryTheory

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

/-- On equally-yawed lit sheets that are year-forward,
bare eye-germ agreement entails equal raw readings. -/
def Radiant (v : Viewer M) (B : Playbill M D ι) :=
  ∀ (p q : Sheet M.N D) (f g : MX M p.box q.box),
    Lit B.edict.st B.edict.head p → Lit B.edict.st B.edict.head q →
    (∀ᶠ i in B.edict.st.U.f, p.tag.year i ≤ q.tag.year i) →
    p.tag.yaw = q.tag.yaw →
    Flare B.edict.st.U v f g → B.reader.map p q f = B.reader.map p q g

namespace Radiant
variable {v : Viewer M} {B : Playbill M D ι}
variable [CastLaw] {b : ℕ} (h : Radiant v B) (s : B.Stocked b)

abbrev patch (d : D) (t : B.edict.Packet) {a b : B.grove.V}
    (f : Shoot M (B.grove.grain a) (B.grove.grain b)) :=
  B.stampMX (i := (a, d)) (j := (b, d)) f.mx t.val

include h s in
private lemma shift (d : D) {a b : B.grove.V} (k : B.grove.graph.edge a b)
    {t : B.edict.Packet} (ha : B.roll.live (a, d) t) (hb : B.roll.live (b, d) t)
    {f} (g : Glint B.grove.hedge.st.U v k.shoot f) :
    B.roll.stroke (.horizontal k d) t = B.reader.map _ _ (patch d t f) := by
  apply h _ _ (patch d t k.shoot) _ (s.lit ha) (s.lit hb)
  · rw [← s.station]
    apply k.legal.width.mono
    intro i e
    exact add_le_add_left (add_le_add_right e _) _
  · rfl
  · rw [← s.station]
    exact (g.flare.wl _).wr _

omit [CastLaw] in
private lemma patch_h (d : D) (t : B.edict.Packet) {a b : B.grove.V}
    (f : B.grove.graph.edge a b) :
    B.edgeMX (.horizontal f d) t = patch d t f.shoot := by
  unfold Playbill.edgeMX Grove.mx patch
  rw [Grove.shoot]

omit [CastLaw] in
private lemma stroke_h (d : D) (t : B.edict.Packet) {a b : B.grove.V}
    (f : B.grove.graph.edge a b) :
    B.roll.stroke (.horizontal f d) t =
      B.reader.map _ _ (patch d t f.shoot) := by
  rw [← patch_h]
  rfl

include s in
private lemma peg {p : Passage M D} (r : p.Valid B.edict)
    (d : D) (t : B.edict.Packet) {a b : B.grove.V} (f : B.grove.graph.edge a b)
    (ha : B.roll.live (a, d) t) (hb : B.roll.live (b, d) t) :
    p.pass false _ _ (patch d t f.shoot) := by
  rw [← patch_h]
  exact s.cast.pass r.toAdmits _ _ ha hb

include h s in
lemma lucent (d : D) : Lucent v (Graph.row _ _ d) B.roll := by
  obtain ⟨p, r, m⟩ := s.verified.via
  constructor <;> dsimp only [Graph.row]
  · exact fun f _ _ g ha hb => shift h s d f ha hb g
  · intro a b f t gl ha hb
    refine (shift h s d f ha hb gl).trans ?_
    have e : patch d t (a := a) (b := b) 0 = 0 := by
      unfold patch Playbill.stampMX
      rw [show (Shoot.mx (M := M) (a := B.grove.grain a) (b := B.grove.grain b) 0) = 0 from rfl]
      erw [MX.wl_zero, MX.wr_zero]
      rfl
    rw [e]
    exact (m.zero _ _ (s.lit ha) (s.lit hb)).2
  · intro a b f g k t gl ha hb
    refine (shift h s d k ha hb gl).trans ?_
    have e : patch d t (f.shoot + g.shoot) =
        patch d t f.shoot + patch d t g.shoot := by
      unfold patch Playbill.stampMX
      rw [show (f.shoot + g.shoot).mx = f.shoot.mx + g.shoot.mx from rfl]
      erw [MX.wl_add, MX.wr_add]
      rfl
    rw [e, stroke_h, stroke_h]
    exact (m.add (s.lit ha) (s.lit hb)
      (peg s r d t f ha hb) (peg s r d t g ha hb)).2
  · intro a f t gl ha
    refine (shift h s d f ha ha gl).trans ?_
    have e : patch d t (a := a) (b := a) (.id _ _) = MX.id _ _ := by
      unfold patch Playbill.stampMX
      erw [Shoot.mx_id, MX.wl_id, MX.wr_id]
      rfl
    rw [e]
    exact (m.id _ (s.lit ha)).2
  · intro a b c f g k t gl ha hb hc
    refine (shift h s d k ha hc gl).trans ?_
    have e : patch d t (f.shoot.seq g.shoot) =
        (patch d t f.shoot).seq (patch d t g.shoot) := by
      unfold patch Playbill.stampMX
      erw [Shoot.mx_seq, MX.wl_seq, MX.wr_seq]
      rfl
    rw [e, stroke_h, stroke_h]
    exact (m.seq (s.lit ha) (s.lit hb) (s.lit hc)
      (peg s r d t f ha hb) (peg s r d t g hb hc)).2

include h s in
lemma burnished [RoofLaw] {Y : Mint B.reader.heart} [Y.up.Additive] {ρ}
    (draw : B.studio.Draws Y ρ) (d : D) : Burnished v (ρ.row d) := by
  apply (h.lucent s d).burnished (F := Y.up) (Test.clean s.rich.resolves) _ s.correct.positive draw
  intro t
  change (B.test.atPacket Y.metal.C t).h.Additive
  infer_instance

end Radiant
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
