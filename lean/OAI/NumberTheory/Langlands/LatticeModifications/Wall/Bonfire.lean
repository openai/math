module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trundle

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Decal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Gloss
public import OAI.NumberTheory.Langlands.AG.BlowupAPI

/-!
# Bonfire: manuscript exchange model for §11 and pressure

## Tour
* Bonfire is a Beacon with an accepted header.
* Thus the Beacon geometry, Drape and rolls all fit that one header.
* `f`: actual Flame carrying the header.
* `fair`: the Beacon roll is a fair roll for this Flame.
* `gloss`: all pigments painted and echoes heard there.
* `vertical`, `ample`: stamps vertical (and relatively ample, solo).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Filter

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {B : Ordnance r.dst} {m n : ℕ}

namespace Beacon

variable {o : r.Spark A} (b : Beacon o) [ChartedAPI R.k]
  (ab : r.Match A B) (pos : 1 ≤ n) (ok : n+3 ≤ m)
  (extra : R.n+3 ≤ m)

include extra in
lemma gloss : (b.roll ab pos ok).Gloss b.toFuel :=
  ⟨b.echoes ab pos ok, b.varnish ab pos ok extra⟩

include extra in
lemma fair (k : ℕ) : (b.roll ab pos ok).Fair (b.cask.flame k) where
  polarized := b.polar _
  loose := b.loose _
  holds := b.holds ab pos ok
  floats := b.floats ab pos ok
  seeded z := by
    have g := b.gloss ab pos ok extra
    have v := g.varnish z .dab
    rw [Fuel.pulp_dab] at v
    exact g.paint z v
  seam := (b.gloss ab pos ok extra).seam k

def needle : Darning (b.M.spool (b.roll ab pos ok).one_le).farm r.dst n where
  cover := (b.roll ab pos ok).port
  src := (b.roll ab pos ok).gate
  tgt := _
  gd := (b.roll ab pos ok).right
  sheet := (b.air _).bed
  over := (b.air _).site ≫ prod.fst ..
  right := (b.air _).rise n

lemma lift {F : R.Alg} (x) (a : (b.needle ab pos ok).sheet F)
    (ha : (b.needle ab pos ok).over.app a =
      (b.M.spool (b.roll ab pos ok).one_le).spIncl.app x) :
    ∃ z, (b.needle ab pos ok).src.app z = x ∧
      (b.needle ab pos ok).tgt.app z = (b.needle ab pos ok).right.app a := by
  let p := b.roll ab pos ok
  let c := b.air p.one_le
  change (c.site.app a).1 = _ at ha
  obtain ⟨u,h1,h2⟩ := c.wake a (by rw [ha]; exact p.spool.foyer_zero _)
  refine ⟨⟨(x,u), (h1.trans ha).symm⟩, rfl, ?_⟩
  refine (c.target (ENat.natCast_le_natCast.mpr p.ge) u).trans ?_
  rw [h2]
  rfl

lemma traverses : r.Traverses A (b.needle ab pos ok) := by
  intro F t C D x h agr z hz
  obtain ⟨y,v,p,h1,h2⟩ := (b.good (b.roll ab pos ok).one_le).bed_play
    b.sound.valid pos (by omega) h agr x hz
  exact ⟨y,p.tied,v,congrArg Prod.fst h1,h2⟩

include ab pos ok extra in
lemma stocks : b.cask.Stocks m n := by
  let p := b.roll ab pos ok
  have he : (1 : ℕ∞) ≤ n := by exact_mod_cast pos
  refine ⟨p.one_le,b.needle ab pos ok, (b.polar _).toValid, ?_,b.traverses ab pos ok⟩
  exact {
    level := he
    surj := p.arch.gate_surj
    horizon := (b.fair ab pos ok extra 0).horizon he
    charted := (b.good _).bed_charted (b.room _)
    lift := b.lift ab pos ok }

theorem nice [Brooke.Bay R] : b.cask.Nice where
  polarized := b.sound.polarized
  loose := b.sound.loose
  quiet := b.quiet
  cool := b.sound.cold
  unary z sol := by
    obtain ⟨c,e,_⟩ := (b.sound.solo z sol).2
    exact ⟨c.toDrape,e⟩
  separated _ _ _ act := act.rattle_open b.sound.valid
  volts _ _ _ _ act ag x z vis := by
    obtain ⟨y,p⟩ := b.bridge act ag x vis
    exact ⟨y,fun i => i.sew x y,p.tied,p.sash,
      fun ht => b.sound.blend_record vis ht p⟩
  stocks n hn := ⟨max (n+3) (R.n+3), b.stocks (r.match_castOrd A) hn
    (le_max_left ..) (le_max_right ..)⟩
  layer n := Layer.water_valid _ _
  rolls h n hn := by
    filter_upwards [eventually_ge_atTop (n+3), eventually_ge_atTop (R.n+3)]
      with m e k using ⟨_, b.fair h hn e k 0⟩

end Beacon
end Shape.Rattle

theorem caskAPI (R : Roster) [FuelAPI R] [ChartedAPI R.k] [Brooke.Bay R]
    [AmpleAPI] [∀ S : Shape R, LandAPI S] (solve : Exchange.LocalSolve) :
    CaskAPI R where
  exists_nice r A o ho := by
    obtain ⟨_,hf⟩ := FuelAPI.exists_sound ho
    obtain ⟨b,_⟩ := hf.beacon solve
    exact ⟨_,b.nice⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {A : Ordnance S}

structure Bonfire (r : S.Rattle) (o : r.Spark A) extends Beacon o where
  min : ℕ
  blowup : IsBlowup (∏ z : r.Hot, z.hub o) M.map
  goodFlame : (toBeacon.cask.flame min).Ok

namespace Bonfire

variable {r : S.Rattle} {o : r.Spark A} (b : r.Bonfire o)

abbrev f : r.Flame A := b.cask.flame b.min

lemma ok : b.f.Ok := b.goodFlame

lemma accept : guild.accept r A b.f.toHdr := ⟨b.f,b.ok,rfl⟩

lemma ample [BlowupAPI] (z : r.Hot) (solo : r.Solo z.i z.a) :
    RelAmple b.f.M.map (b.f.stamp z).L.val :=
  BlowupAPI.ample (b.sound.solo z solo).1 (b.f.stamp z).stamp (b.sound.ideal z)

lemma vertical (z : r.Hot) {C : R.Alg} (x : b.f.M.space C)
    (h : IsUnit (b.f.M.param.val x)) :
    (b.f.stamp z).ideal.val x = ⊤ := by
  apply top_unique
  rw [← Ideal.span_singleton_eq_top.mpr (h.pow (o.order z.i))]
  refine le_trans (b.coal z |>.mul x).ge ?_
  exact Ideal.mul_le_left

lemma fair [ChartedAPI R.k] {B : Ordnance r.dst}
    (ab : r.Match A B) {m n : ℕ} (pos : 1 ≤ n) (e : n+3 ≤ m) (k : R.n+3 ≤ m) :
    (b.roll ab pos e).Fair b.f :=
  b.toBeacon.fair ab pos e k _

end Bonfire
end Shape.Rattle

class BonfireAPI (R : Roster) : Prop where
  uniform {S : Shape R} (r : S.Rattle) :
    ∃ m, ∀ (A : Ordnance S), A.Body →
      ∀ (o : r.Spark A), o.Valid → ∃ b : r.Bonfire o, b.min = m

lemma BonfireAPI.exists_bonfire {R : Roster} [BonfireAPI R] {S : Shape R}
    (r : S.Rattle) (A : Ordnance S) (body : A.Body)
    (o : r.Spark A) (v : o.Valid) : Nonempty (r.Bonfire o) := by
  obtain ⟨_,h⟩ := BonfireAPI.uniform r
  obtain ⟨b,_⟩ := h A body o v
  exact ⟨b⟩

theorem flame_of_bonfire (R : Roster) [BonfireAPI R] : FlameAPI R where
  exists_ok r A _ b o ho := by
    obtain ⟨y⟩ := BonfireAPI.exists_bonfire r A b o ho
    exact ⟨y.f,y.ok⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
