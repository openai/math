module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Whisk
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Book

/-!
# Acceptance against fares on tests; the fresh taps pass
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


variable {D : Setting R} {a : Axle D S} {b : a.Float} {Z : Screen D S}
variable {L : ℕ} {T : Trait S} {Y : Space R.k}

def Accept (b : a.Float) (L : ℕ) {f : Y ⟶ Z.space} (h : VHeight ((Z.param T).over f)) :
    Prop :=
  ∀ {F : FieldOver R.toGround} {C : Scene S F} {t N s} {g : Tariff D C}
    (x : Y F.ring) (hx) {p},
    Watches b T L s t N g →
    (Z.param T).val (f.app x) = (t : F.ring) →
    Fare a Z s L g (f.app x) p →
    h F.naturalEnv ⟨x,hx⟩ = p

abbrev sipMap (f : Y ⟶ Z.space) (c : Y ⟶ land S) :=
  prod.lift (f ≫ Z.t) c

abbrev sip (a : Axle D S) (T : Trait S) (f : Y ⟶ Z.space) (c : Y ⟶ land S) :
    VHeight ((Z.param T).over f) :=
  a.poly.over (sipMap f c)

open Classical in
def Tapper.charge (p : Tapper b Z T) (d : D.Stone) : VHeight ((Z.param T).over p.f) :=
  if d ∈ a.window then sip a T p.f (p.j ≫ Heat.coord) else 0

open Heat

lemma Stir.symm {A : R.Alg} {x y : Z.space A} (st : Stir T x y) : Stir T y x := by
  obtain ⟨α,h,rfl⟩ := st
  refine ⟨α⁻¹, by erw [Z.t_lift]; exact h.inv, (Z.reframe T).act_inv⟩

variable [CabinLaw S]

section

variable {F : FieldOver R.toGround} {C : Scene S F} {t : unitBall F.K}
  {N : Precision S} {s r : ℝ} {g : Tariff D C} {d : D.Stone}

lemma Fare.stir [NeZero Z.level] {x y : Z.space F.ring}
    (h : Fare a Z s L g x r)
    (watch : Watches b T L s t N g)
    (time : (Z.param T).val x = (t : F.ring)) (st : Stir T x y) :
    Fare a Z s L g y r := by
  obtain ⟨_,_,rfl⟩ := st
  exact h.move watch time _ 0 (T.nudge_zero ..).symm _ _ _

lemma Fare.dry {x : Z.space F.ring} (h : Fare a Z s L g x r)
    (setup : SetUp a Z L) (watch : Watches b T L s t N g)
    (gate : Z.space.map F.red x = gate Z a.b d)
    (hd : d ∉ a.sat) : r = 0 :=
  (h.toQuote (shaded_gate x d gate)).dry setup watch d gate hd

lemma Fare.wet {x : heat b Z F.ring} (h : Fare a Z s L g (left.app x) r)
    (setup : SetUp a Z L) (watch : Watches b T L s t N g)
    (now : (Z.param T).val (left.app x) = (t : F.ring))
    (gate : Z.space.map F.red (left.app x) = gate Z a.b d)
    (zero : (land S).map F.red (coord.app x) = zero S)
    (hd : d ∈ a.window) (v : R.line F.ring) (hx)
    (e : time.app x = v) :
    r = a.poly F.naturalEnv ⟨(v,coord.app x),hx⟩ := by
  replace e := (lap_time x).trans e
  subst v
  exact (h.toQuote (shaded_gate _ d gate)).wet setup watch d gate hd _ _ _ zero
    (by rw [lap_time]; exact now) (base x)

end

variable [NeZero Z.level]

lemma Tapper.Neat.charged {d : D.Stone} {p : Tapper b Z T}
    (LAND : Painted (land S))
    (good : a.Good) (ready : b.Ready) (setup : SetUp a Z L)
    (n : p.Neat d) : Accept b L (p.charge d) := by
  intro F C t N s g x hx r w now h
  have st := p.stir x
  let v := p.j.app x
  have price : Fare a Z s L g (left.app v) r := h.stir w now st.symm
  have e : Z.t.app (p.f.app x) = time.app v := st.time
  have now' : core.proj R.p _ (time.app v) = (t : F.ring) := by rw [← e]; exact now
  let v₀ := (heat b Z).map F.red v
  have zero : time.app v₀ = (0 : R.Coord _) :=
    (time.naturality ..).trans (red_time w.small _ now')
  by_cases sh : Shaded a Z (left.app v)
  · have fr := n.fresh (p.Y.map F.red x)
    rw [p.j.naturality] at fr
    rw [Shaded,← left.naturality] at sh
    obtain ⟨co,gate⟩ := fr.clean zero sh
    rw [left.naturality] at gate
    rw [coord.naturality] at co
    unfold charge
    split
    next hd => exact (price.wet setup w now' gate co hd _ hx e.symm).symm
    next hd => exact (price.dry setup w gate (n.eligible.resolve_left hd)).symm
  · rw [price.off w sh]
    unfold charge
    split
    · change a.poly F.naturalEnv ⟨(_,coord.app v),hx⟩ = 0
      by_contra ne
      have co := good.punctual _ _ _ _ ne
      erw [center_red] at co
      have co₀ : coord.app v₀ = Axle.zero S :=
        (coord.naturality ..).trans (LAND.distinct co)
      apply sh
      rw [Shaded,← left.naturality]
      change spot (Z.base.app (left.app v₀)) ∈ _
      rw [special ready zero,co₀,stub,comp_app,good.zero]
      exact shade_self _ _
    · rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
