module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Eave
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Summon
public import OAI.NumberTheory.Langlands.AG.TapLiftAPI

/-!
# Closed-point criterion and common-dimension tap criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


structure Peppy (X : Space R.k) : Prop extends Painted X where
  fills (x : X.Pt) : IsClosed {x} → ∃ y, spot y = x
  meets (s : Set X.Pt) : IsLocallyClosed s → s.Nonempty → ∃ y, spot y ∈ s

class IrisLaw (R : Roster) : Prop where
  eyes {X : Space R.k} : Charted X → Peppy X

variable [ChartDimAPI R.k]
variable {X Y : Space R.k} {d : ℕ∞}

lemma coverTap {f : Y ⟶ X} {x : X R.home} (rx : Roof X d) (ry : Roof Y d)
    (px : Painted X) (py : Peppy Y) (h : ∃! y, f.app y = x) :
    QFTap f (spot x) := by
  obtain ⟨y,e,u⟩ := h
  refine ⟨ry.chart,spot y,(spot_map ..).trans (congrArg spot e),
    ⟨_,isOpen_univ,trivial,(Set.finite_singleton (spot y)).subset ?_⟩, ?_⟩
  · rintro w ⟨-,hw⟩
    by_contra hn
    obtain ⟨z,hz,ne⟩ := py.meets _
      (((px.closed x).preimage (continuous_ptMap f)).isLocallyClosed.inter
      (py.closed y).isOpen_compl.isLocallyClosed) ⟨w,hw,hn⟩
    rw [Set.mem_preimage, spot_map] at hz
    exact ne (congrArg spot (u z (px.distinct hz)))
  · obtain ⟨z,hz,k⟩ := ry.wide rx (spot y)
    exact ⟨z,hz,fun w _ => k w⟩

omit [ChartDimAPI R.k] in
lemma spot_mem {s : Set X.Pt} {x : X R.home} :
    (X.onSet s).mem x ↔ spot x ∈ s := by
  rw [spot_point]
  exact ⟨fun h => h ⊥,fun h p => by rwa [show p = ⊥ from Subsingleton.elim ..]⟩

variable [IrisLaw R]

lemma tap {f : Y ⟶ X} {x : X R.home} (rx : Roof X d) (ry : Roof Y d)
    (h : ∃! y, f.app y = x) : QFTap f (spot x) :=
  coverTap rx ry (IrisLaw.eyes rx.chart).toPainted (IrisLaw.eyes ry.chart) h

lemma throughOpen {s : Set X.Pt} (op : IsOpen s) {x : X R.home} (mem : spot x ∈ s)
    (rx : Roof X d) : QFTap (X.onSet s).ι (spot x) :=
  tap rx (rx.openImm (openImm_onSet op)) ⟨⟨x, spot_mem.mpr mem⟩, rfl, fun _ e => Subtype.ext e⟩

variable [TapLiftAPI R.k] {F : FieldOver R.toGround}

omit [ChartDimAPI R.k] [IrisLaw R] [TapLiftAPI R.k] in
lemma ac (F : FieldOver R.toGround) : IsAlgClosed F.naturalEnv.K :=
  IsAlgClosed.of_ringEquiv F.K F.naturalEnv.K (RingEquiv.refl _)

omit [ChartDimAPI R.k] in
lemma liftTap {f : Y ⟶ X} {x : X F.ring} (rx : Roof X d)
    (h : QFTap f (spot (X.map F.red x))) : ∃ y, f.app y = x :=
  letI := ac F
  h.lift rx.chart rx.normal ((IrisLaw.eyes rx.chart).closed _) F.naturalEnv x
    (center_red x).le

lemma liftThrough {f : Y ⟶ X} {y : Y R.home} {x : X F.ring}
    (rx : Roof X d) (ry : Roof Y d)
    (iso : IsolatedAt f (post y))
    (e : X.map F.red x = f.app y) :
    ∃ z, f.app z = x ∧ Y.map F.red z = y := by
  obtain ⟨s,op,mem,h⟩ := iso
  let g := (Y.onSet s).ι ≫ f
  have only (z) (eq : g.app z = X.map F.red x) : z.1 = y := by
    apply (IrisLaw.eyes ry.chart).distinct
    apply h _ (spot_mem.mp z.2)
    change _ = ptMap f (spot _)
    rw [spot_map,spot_map]
    exact congrArg spot (eq.trans e)
  have ht : QFTap g (spot (X.map F.red x)) :=
    tap rx (ry.openImm (openImm_onSet op))
      ⟨⟨y,spot_mem.mpr mem⟩,e.symm,fun z eq => Subtype.ext (only z eq)⟩
  obtain ⟨z,hz⟩ := liftTap rx ht
  exact ⟨_,hz,only ((Y.onSet s).space.map F.red z) (by rw [g.naturality,hz])⟩

lemma takes [RoofLaw R.toGround] [WingIsolation R] : Takes S := by
  intro b f m _ hair _ x eq
  obtain ⟨_,rx,ry⟩ := side_roof S m
  exact liftThrough rx ry hair.loose eq

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
