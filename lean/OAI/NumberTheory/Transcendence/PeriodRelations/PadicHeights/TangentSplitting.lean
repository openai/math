module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Rigidification

/-!
Explicit tangent splittings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open DualNumber

variable {R S : Type} [CommRing R] [CommRing S]
namespace Ink
def dart (r : R) : Ink R[ε] :=
  fromU (Units.mkOfMulEqOne (⟨1, r⟩ : R[ε]) ⟨1, -r⟩ (by
    apply TrivSqZeroExt.ext
    · exact one_mul _
    · change 1 * (-r) + r * 1 = 0
      simp))

@[simp] lemma red_dart (r : R) : map (red R) (dart r) = 0 :=
  val_injective rfl

@[simp] lemma tick_dart (r : R) : tick (dart r) = r :=
  tick_ext _ _ (one_mul _)

lemma dart_eq {z : Ink R[ε]} (h : map (red R) z = 0) :
    dart (tick z) = z := by
  have e : z.val.fst = 1 := congrArg val h
  apply val_injective
  ext
  · exact e.symm
  · simpa [e] using! tick_val z

lemma dart_desc {z : Ink R[ε]} {r : R}
    (h : map (red R) z = 0) (e : tick z = r) : dart r = z :=
  e ▸ dart_eq h

lemma scale_tick (r : R) (a : Ink R[ε]) :
    tick (map (dualScale r) a) = r * tick a :=
  tick_ext _ _ (by simp only [val_map,dualScale_fst,dualScale_snd,
    mul_left_comm a.val.fst r,tick_val])

end Ink

variable [IsLocalRing R] [IsLocalRing S] {k : Type} [Field k] {X Y : AGp (Sp k)}
    {s : (Sp k).pt R} {t : (Sp k).pt S}

/-- Tangent splitting: gives frame over trajectory v at x, reducing to 1,
respecting addition of trajectories (i.e. right multiplication of frames)
and scalar action on ε. -/
structure Tango (B : Biext X Y) (x : X.pt s) (z : Y.Lie s → Ink R[ε]) : Prop where
  origin (v) : Ink.map (red R) (z v) = 0
  step (v w) :
    z (v+w) = B.r (X.liftDual s x) v.dualPt w.dualPt + z v + z w
  scale (r : R) (v) : z (r • v) = Ink.map (dualScale r) (z v)

variable {B : Biext X Y}

def Tango.slope {x : X.pt s} {z} (h : Tango B x z) : Y.Lie s →ₗ[R] R where
  toFun v := Ink.tick (z v)
  map_add' _ _ := by rw [h.step,map_add,map_add,B.tick_r,zero_add]
  map_smul' _ _ := by rw [h.scale,Ink.scale_tick]; rfl

namespace Rig
variable (V : Rig B)

def dance (a : V.G.pt s) (v : Y.Lie s) :=
  Ink.dart (V.note a v)

@[simp] lemma tick_dance (a : V.G.pt s) (v : Y.Lie s) : Ink.tick (V.dance a v) = V.note a v :=
  Ink.tick_dart _

@[simp] lemma red_dance (a : V.G.pt s) (v : Y.Lie s) : Ink.map (red R) (V.dance a v) = 0 :=
  Ink.red_dart _

omit [IsLocalRing R] in
lemma asRed : X.map (red R) (thick_red s) = X.redDual s := rfl

lemma tango (a : V.G.pt s) : Tango B (V.p.pt s a) (V.dance a) where
  origin v := V.red_dance a v
  step v w := by
    refine Ink.dart_desc ?_ (by simp [B.tick_r])
    simp [← B.local_r (red R) (thick_red s),asRed]
  scale r v := by
    refine Ink.dart_desc ?_ (by simp [Ink.scale_tick])
    rw [Ink.map_map]
    exact V.red_dance a v

lemma represents (x : X.pt s) (z) (h : Tango B x z) :
    ∃! a, V.p.pt s a = x ∧ V.dance a = z := by
  have e : V.dance (V.pt x h.slope) = z := by
    funext v
    rw [dance,note_pt]
    exact Ink.dart_eq (h.origin v)
  exact ⟨_,⟨V.p_pt x _,e⟩, fun a ha => V.ext_pt (by simp [ha.1]) (LinearMap.ext fun v => by
    rw [← tick_dance,← tick_dance,ha.2,e])⟩

lemma dance_add (a b : V.G.pt s) (v : Y.Lie s) :
    V.dance (a+b) v =
      B.l (X.liftDual s (V.p.pt s a)) (X.liftDual s (V.p.pt s b)) v.dualPt +
      V.dance a v + V.dance b v :=
  Ink.dart_desc (by simp [← B.local_l (red R) (thick_red s),asRed])
    (by simp [V.note_add,B.d_apply])

lemma dance_map (φ : R →+* S) (h : s.map φ = t) (a : V.G.pt s) (v : Y.Lie s) :
    V.dance (V.G.map φ h a) (Y.lieMap φ h v) =
      gap B.L (mapCoeff φ) (X.liftDual s (V.p.pt s a)) v.dualPt +
      Ink.map (mapCoeff φ) (V.dance a v) := by
  refine Ink.dart_desc ?_ (by simp [note_map,tip])
  have e : (red S).comp (mapCoeff φ) = φ.comp (red R) := rfl
  rw [map_add,Ink.map_map,e,← Ink.map_map,V.red_dance,map_zero,add_zero,gap]
  have l := tr_comp B.L (mapCoeff φ) (red S) (pairPt (X.liftDual s (V.p.pt s a)) v.dualPt).val
  rw [e,tr_comp,tr_local _ (red S),tr_local _ (red R),map_zero,zero_add,add_zero,
    ← val_map _ (thick_red s)] at l
  rw [← l,map_pairPt,asRed,asRed,redDual_dualPt]
  exact B.ax.zero_right ..

lemma dance_ext {a b : V.G.pt s} (e : V.p.pt _ a = V.p.pt _ b) (d : V.dance a = V.dance b) :
    a = b :=
  V.ext_pt e (LinearMap.ext fun v => by rw [← tick_dance,← tick_dance,d])

lemma dance_map_unique (φ : R →+* S) (h : s.map φ = t) (a : V.G.pt s) (b : V.G.pt t)
    (e : V.p.pt t b = X.map φ h (V.p.pt s a))
    (d : ∀ v, V.dance b (Y.lieMap φ h v) =
      gap B.L (mapCoeff φ) (X.liftDual s (V.p.pt s a)) v.dualPt +
      Ink.map (mapCoeff φ) (V.dance a v)) :
    b = V.G.map φ h a :=
  V.ext_pt (by simpa using e) (covector_ext φ h (fun v => by
    rw [← tick_dance,← tick_dance,d,dance_map]))

lemma Over.dance {X' Y' : AGp (Sp k)} {C : Biext X' Y'} {W : Rig C}
    {f : X ⟶ X'} {g : Y' ⟶ Y} {σ : Slant B C f g} {l : V.G ⟶ W.G}
    (h : V.Over W σ l) (a : V.G.pt s) (v : Y'.Lie s) :
    W.dance (l.pt s a) v = σ.val (X.liftDual s (V.p.pt s a)) v.dualPt + V.dance a (g.d s v) :=
  Ink.dart_desc (by simp [Slant.val, ← σ.gauge.at_local (red R) (thick_red s),asRed])
    (by simp [h.note,σ.d_apply])

lemma Under.dance {k' : Type} [Field k'] {u : Sp k ⟶ Sp k'} {X' Y' : AGp (Sp k')}
    {C : Biext X' Y'} {W : Rig C} {s' : (Sp k').pt R} {a : Cart u X X'} {b : Cart u Y Y'}
    {c : Cart u V.G W.G} (h : V.Under W a b c) (e : u.pt s = s') (z : V.G.pt s) (v : Y.Lie s) :
    W.dance (c.pt e z) (b.d e v) = V.dance z v :=
  congrArg Ink.dart (h.note ..)

end Rig

namespace Row
variable {x : X.ratPt} (D : Row B x)

lemma red_ink_dualPt (w : D.G.Lie s) :
    Ink.map (red R) (D.ink w.dualPt) = 0 := by
  rw [← D.ink_local _ (thick_red s),Rig.asRed,redDual_dualPt,D.ink_zero]

lemma dance_iff (V : Rig B) (a : V.G.pt s) (w : D.G.Lie s) :
    D.ink w.dualPt = V.dance a (D.p.d s w) ↔ D.nu (V.note a) w = 0 := by
  rw [nu_apply,tick_apply,sub_eq_zero]
  exact ⟨fun h => by rw [h,V.tick_dance], fun h =>
    (Ink.dart_desc (D.red_ink_dualPt w) h).symm⟩

lemma section_classify (V : Rig B) (l : Y.Lie s →ₗ[R] D.G.Lie s)
    (hl : ∀ v, D.p.d s (l v) = v) :
    ∃! a, V.p.pt s a = X.ratMap s x ∧ ∀ v, D.nu (V.note a) (l v) = 0 := by
  simp only [nu_apply,hl,sub_eq_zero]
  exact ⟨V.pt _ (D.tick s ∘ₗ l), ⟨V.p_pt ..,by simp⟩, fun a ha =>
    V.ext_pt (by rw [ha.1,V.p_pt]) (by rw [V.note_pt]; exact LinearMap.ext (fun v => (ha.2 v).symm))⟩

lemma graph_classify (c : Y.Lie s →ₗ[R] R) :
    ∃ l : Y.Lie s →ₗ[R] D.G.Lie s, ∀ v w, l v = w ↔ D.p.d s w = v ∧ D.nu c w = 0 := by
  let e := LinearEquiv.ofBijective _ (D.tick_product (s := s))
  refine ⟨e.symm.toLinearMap ∘ₗ (LinearMap.id.prod c), fun v w => ?_⟩
  change e.symm (v,c v) = w ↔ _
  rw [eq_comm,← e.injective.eq_iff,e.apply_symm_apply,nu_apply,sub_eq_zero]
  exact (Prod.mk.injEq ..).to_iff.trans (and_congr_right (fun h => by rw [h]))

end Row

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
