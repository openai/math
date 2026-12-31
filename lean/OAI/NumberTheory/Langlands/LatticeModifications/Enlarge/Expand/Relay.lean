module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Mount
public import OAI.NumberTheory.Langlands.Reamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Packed
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.TFun
import OAI.NumberTheory.Langlands.OfCategoryBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Extending a passive transition through amplification

Take full amplification at the source and possibly partial amplification at
the target. We show an exact length-preserving tensor embedding of the
passive categories, compatible with the packs, gives an exact length-preserving
realization on the stocks (given soundness at the source).
The construction goes through predicates; we also give the formula on
battery-presented arrows.

At the end: a predicate `Mount.Covers` on arrows, for use at enlarged
coefficients and supports.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand

open scoped Ac

section

variable {N L : Ac}
  [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
  [Tensor L] [Abel L] [Measured L] [TensorMeasured L]
  {S T : Store} {B : ChartBook S} {D : ChartBook T}
  {K : PackOn B N} {J : PackOn D L}

variable {T' : Store} {σ : T.Hom T'}
variable {ρ : S.Hom T} {p : B.Morphism D ρ} {F : TFun N L}
  {U : Amplified K} {V : Packed J σ} {c : K.Transport J p F}

open WireSys.Amplifier (adapter)

/-- Realizes the smaller stock in the larger, by transporting
each presentation literally (with the indicated battery conversion). -/
structure Relay (U : Amplified K) (V : Packed J σ)
    (c : K.Transport J p F) where
  mount : Mount U.w (V.w.pull F) (ρ.seq σ)
  scale : F.toAF.Scales 1
  base {X} (a : Sb X) : mount.e.sb (U.amp.base a) = V.amp.base (F.sub a)
  close (i) {X} (a : Sb (K.bat i ⊗ₒ X)) :
    mount.e.sb (U.amp.close i a) =
      V.amp.close (p i) ((adapter c i X).inv.push (F.sub a))

private def route (h : F.toAF.Scales 1) :
    (WireSys.ofCategory N).Emb F.wireSys where
  toHom := h.exact.hom
  app_cyl Y X a := by
    change Sb X at a
    change F.sub ((tRight Y).sub a) =
      (F.mul X Y).hom.push ((tRight (F Y)).sub (F.sub a))
    rw [← Sb.tensor_top, F.sub_tensor h.exact.rightExact, AF.sub_top, Sb.tensor_top]
  rk_app a := h.sb_eq a

theorem relay [Reamp.{0}] [HasDenseExtensions.{0}]
    (U : Amplified K) [U.w.Sound] (V : Packed J σ)
    (c : K.Transport J p F) (h : F.toAF.Scales 1) : Nonempty (Relay U V c) := by
  -- Pull back the second amplifier along the storage map.
  obtain ⟨A, hA⟩ := Reamp.pull V.amp c
  have g : A.Dances (ρ.seq σ) (V.w.pull F).ctrl.storage := hA.dances V.dances
  -- Lift on cuts (automatically compatible with storage).
  let f := route h
  let e : U.w.port.Emb (V.w.pull F).port := U.full.liftEmb A f
  obtain ⟨M, eq⟩ := mount (W := U.w) (V := V.w.pull F) (ρ := ρ.seq σ) V.unit e
    (fun m _ a => WireSys.Amplifier.liftSpec_move U.full f.spec U.dances g m a)
    (fun h => WireSys.Amplifier.liftSpec_support U.full f.spec U.dances g h)
  refine ⟨⟨M, h, ?_, ?_⟩⟩
  · intro X a
    rw [eq]
    exact (WireSys.Amplifier.liftEmb_base U.full A f a).trans (hA.base _)
  · intro i X a
    rw [eq]
    exact (WireSys.Amplifier.liftEmb_close U.full A f i a).trans (hA.close i _)

/-!
## The promotion formula on battery-presented arrows

Extending an old entry through a relay means applying the passive
functor on a presentation, at the specified new storage position.
The proof passes through graphs (the relay formula itself
applies to arbitrary predicates).
-/

section

variable {W : Stock L T'} (A : (WireSys.ofCategory L).Amplifier J W.sys)

private theorem tracks (M : Hoist U.w (W.pull F)) (h : F.toAF.Scales 1)
    (close : ∀ i {X} (a : Sb (K.bat i ⊗ₒ X)), M.e.sb (U.amp.close i a) =
      A.close (p i) ((adapter c i X).inv.push (F.sub a)))
    (i) {X Y} (f : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) :
    M.read (M.push.map (U.feed i f)) =
      (A.pre (Packed.unscale L)).tick (p i)
        ((adapter c i X).hom ≫ₐ F.map f ≫ₐ (adapter c i Y).inv) := by
  let u := tLeft (K.bat i)
  let v := tLeft (J.bat (p i))
  let back : AI (F.toAF.seq v) (u.seq F.toAF) :=
    ⟨adapter c i, by
      intro X Y f
      -- Adapter naturality as in ../../../WireSys/Amplifier/ReampPull.
      change _ ◁ₐ F.map f ≫ₐ (c.bat i).hom ▷ₐ _ ≫ₐ (F.mul ..).hom =
        ((c.bat i).hom ▷ₐ _ ≫ₐ (F.mul ..).hom) ≫ₐ F.map (_ ◁ₐ f)
      rw [raₐ% wl_seq_wr, Mor.seq_assoc, ← F.mul_nat_left, raₐ% wr_seq_wl]⟩
  rw [M.arrow]
  apply (W.pull F).F.graphSb_inj.mp
  rw [← M.e.graph, U.graph_feed, close]
  calc
    _ = A.close (p i) ((F.toAF.seq v).graphSb (switch back.symm (F.map f))) := by
      rw [switch_graph h.exact]
      rfl
    _ = _ := ((A.pre (Packed.unscale L)).socket (p i)).hom.wireSb_graph_seq F.toAF _

/-- Variant for an amplifier without support or movement assumptions. -/
theorem hoist_feed [Reamp.{0}] [HasDenseExtensions.{0}]
    (U : Amplified K) [U.w.Sound] (c : K.Transport J p F)
    (h : F.toAF.Scales 1) (hu : W.port.W = 1) :
    ∃ M : Hoist U.w (W.pull F), ∀ i {X Y} (f : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)),
      M.read (M.push.map (U.feed i f)) =
        (A.pre (Packed.unscale L)).tick (p i)
          ((adapter c i X).hom ≫ₐ F.map f ≫ₐ (adapter c i Y).inv) := by
  -- Same construction as relay.
  obtain ⟨P, hp⟩ := Reamp.pull A c
  obtain ⟨M, eq⟩ := hoist (W := U.w) (V := W.pull F) hu (U.full.liftEmb P (route h))
  refine ⟨M, tracks A M h ?_⟩
  intro i X a
  rw [eq]
  exact (WireSys.Amplifier.liftEmb_close U.full P (route h) i a).trans (hp.close i _)

end

theorem Relay.map_feed (R : Relay U V c) (i) {X Y}
    (f : Mor (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)) :
    R.mount.read (R.mount.push.map (U.feed i f)) =
      V.feed (p i) ((adapter c i X).hom ≫ₐ F.map f ≫ₐ (adapter c i Y).inv) :=
  tracks V.amp R.mount.toHoist R.scale R.close i f

end

/-!
## Working on the smaller wire skeleton

Active structure on the extended wires can be read in the larger stock:
`Hoist.read` is the additive bijection (preserving composition and passive arrows
by `switch_seq` and `switch_map`). Whiskering there is physical whiskering,
adjusted for the tensor constraint. Use all arrows supported on the image
region plus chosen new storage. For the skeleton (up to isomorphism) result, we require
also a bank there, soundness of the source and matching at the target.
-/

variable {N L : Ac} [Tensor N] [Tensor L] {S T : Store}
  {F : TFun N L} {W : Stock N S} {V : Stock L T}
  {ρ : S.Hom T}

theorem supports_pull (V : Stock L T) (F : TFun N L) (t : T.Region)
    {X Y} (f : V.arr (F X) (F Y)) :
    (V.pull F).stored.Supports t f ↔ V.stored.Supports t f := by
  simp only [Stored.Supports, V.pull_move]

namespace Hoist

variable (M : Hoist W (V.pull F)) {X Y : N}

theorem read_wr (f : Mor ((W.F.seq M.push) X) ((W.F.seq M.push) Y)) (Z : N) :
    V.A.wr (M.read f) (F Z) ≫ₐ V.F.map (F.mul Y Z).hom =
      V.F.map (F.mul X Z).hom ≫ₐ M.read (M.active.wr f Z) := by
  rw [V.pull_wr F (M.read f)]
  exact congrArg _ (switch_wr M.iso _ f Z).symm

theorem read_wl (Z : N) (f : Mor ((W.F.seq M.push) X) ((W.F.seq M.push) Y)) :
    V.A.wl (F Z) (M.read f) ≫ₐ V.F.map (F.mul Z Y).hom =
      V.F.map (F.mul Z X).hom ≫ₐ M.read (M.active.wl Z f) := by
  rw [V.pull_wl F (M.read f)]
  exact congrArg _ (switch_wl M.iso _ Z f).symm

end Hoist

namespace Mount

variable (M : Mount W (V.pull F) ρ) {X Y : N}

/-- Supports for the enlarged graph. In applications take extra
positions disjoint from those coming from the smaller store. -/
def Covers (extra : T.Region) (r : S.Region)
    (f : Mor ((W.F.seq M.push) X) ((W.F.seq M.push) Y)) : Prop :=
  V.stored.Supports (ρ.region r ⊔ extra) (M.read f)

theorem old (extra : T.Region) {r} {f : W.arr X Y} (h : W.stored.Supports r f) :
    M.Covers extra r (M.push.map f) :=
  ((supports_pull ..).mp (M.supports_arrow h)).mono le_sup_left

theorem commute {extra} (he : Disjoint extra (ρ.region ⊤))
    {r s} {Z Z'} {f : Mor ((W.F.seq M.push) X) ((W.F.seq M.push) Y)}
    {g : W.arr Z Z'} (hf : M.Covers extra r f) (hg : W.stored.Supports s g)
    (d : Disjoint r s) : M.active.Commute f (M.push.map g) :=
  (commute_adjust ..).mpr (((supports_pull ..).mpr hf).commute (M.supports_arrow hg)
    ((ρ.disjoint d).sup_left (he.mono_right (ρ.mono le_top))))

end Mount

/-- Every larger auxiliary wire is represented on the smaller wire
skeleton, already on a prescribed bank (e.g. that for seed entries). -/
theorem Hoist.basis [W.Sound]
    [Abel L] [Measured L] [TensorMeasured L]
    {R : Store} {D : ChartBook R} {J : PackOn D L} {σ : R.Hom T}
    {U : Packed J σ}
    (M : Hoist W (U.w.pull F)) (h : U.MatchesWires)
    {b} (hb : T.Bank b) (Y : L) :
    ∃ (X : N), W.rank X = len L Y ∧
      ∃ e : IsoA (U.w.F (F X)) (U.w.F Y), U.w.stored.Supports b e.hom := by
  obtain ⟨X, x⟩ := Stock.Sound.avail (W := W) _ ((len _).nonneg Y)
  have r : W.rank X = U.w.rank (F X) := M.e.asSpec.rank_eq _
  exact ⟨X, x, h.bank hb ((r.trans (U.rank _)).symm.trans x)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand
