module

public import OAI.NumberTheory.Langlands.WireSys.ULSpec
import OAI.NumberTheory.Langlands.RankPP.Transport

/-! Test-by-test eventual specialization. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys

open Filter

variable {C : Ac} [Tensor C] {I J : Type*} {S T : WireSys C} {D : I → WireSys C}

structure EvSpec (l : Filter I) (f : ∀ i, ∀ {X}, S.pred X → (D i).pred X) : Prop where
  top (X) : ∀ᶠ i in l, f i (⊤ : S.pred X) = ⊤
  bot (X) : ∀ᶠ i in l, f i (⊥ : S.pred X) = ⊥
  inc {X Y} (a : Mor X Y) {x y} : S.map a x ≤ y → ∀ᶠ i in l, (D i).map a (f i x) ≤ f i y
  cyl (Y) {X} (x : S.pred X) :
    ∀ᶠ i in l, f i (S.ten.cyl Y x) = (D i).ten.cyl Y (f i x)
  rank {X} (x : S.pred X) : ∀ᶠ i in l, rk (f i x) = rk x

namespace EvSpec

variable {l : Filter I} {f : ∀ i, ∀ {X}, S.pred X → (D i).pred X} {X Y : C}

theorem map_iso (h : EvSpec l f) (e : IsoA X Y) (x : S.pred X) :
    ∀ᶠ i in l, f i (S.map e.hom x) = (D i).map e.hom (f i x) := by
  filter_upwards [h.inc e.hom (x := x) le_rfl, h.rank x, h.rank (S.map e.hom x)]
    with i hi hx hy
  exact (eq_of_le_of_rk_ge hi (by rw [(D i).rk_map_hom, hx, hy, S.rk_map_hom])).symm

theorem lcyl (h : EvSpec l f) (X) (y : S.pred Y) :
    ∀ᶠ i in l, f i (S.ten.lcyl X y) = (D i).ten.lcyl X (f i y) := by
  filter_upwards [h.map_iso (tBraid Y X) (S.ten.cyl X y), h.cyl X y] with i h₁ h₂
  rw [TensorPP.lcyl, TensorPP.lcyl, h₁, h₂]

noncomputable def lift {U : UFrame I} (h : EvSpec U.f f) (L : UL U D T) : S.Spec T where
  sp x := L.cls fun i => f i x
  sp_top := (L.cls_congr (h.top _)).trans L.cls_top
  sp_bot := (L.cls_congr (h.bot _)).trans L.cls_bot
  inc a _ _ hi := by rw [← L.cls_map]; exact L.cls_le (h.inc a hi)
  sp_cyl Y _ x := (L.cls_congr (h.cyl Y x)).trans (L.cls_cyl ..)
  rk_sp x := tendsto_nhds_unique (L.tendsto_rk _)
    (tendsto_const_nhds.congr' (EventuallyEq.symm (h.rank x)))

theorem post (h : EvSpec l f) {E : I → WireSys C} (g : ∀ i, (D i).Spec (E i)) :
    EvSpec l (fun i _ x => (g i).sp (f i x)) where
  top X := (h.top X).mono fun i hi => hi ▸ (g i).sp_top
  bot X := (h.bot X).mono fun i hi => hi ▸ (g i).sp_bot
  inc a _ _ hi := (h.inc a hi).mono fun i hi => (g i).inc a hi
  cyl Y _ x := (h.cyl Y x).mono fun i hi => by rw [hi, Spec.sp_cyl]
  rank x := (h.rank x).mono fun _ hi => by rw [Spec.rk_sp, hi]

theorem all (l : Filter I) (g : ∀ i, S.Spec (D i)) :
    EvSpec l (fun i => (g i).sp) where
  top _ := Eventually.of_forall fun i => (g i).sp_top
  bot _ := Eventually.of_forall fun i => (g i).sp_bot
  inc a _ _ h := Eventually.of_forall fun i => (g i).inc a h
  cyl Y _ x := Eventually.of_forall fun i => (g i).sp_cyl Y x
  rank x := Eventually.of_forall fun i => (g i).rk_sp x

/-- Taking an echo after a specialization. The latter may depend on an
auxiliary index; assume the residual sample is generic even with that
index made available. -/
theorem after {Z : Type*} {b : Filter Z} {π : I → J} {z : I → Z} {P : WireSys C}
    (pick : ∀ r : J → Z → Prop, (∀ j, ∀ᶠ w in b, r j w) → ∀ᶠ i in l, r (π i) (z i))
    (e : P.Echo T b) (g : J → S.Spec P) :
    EvSpec l (D := fun _ => T) (fun i _ x => e.rep ((g (π i)).sp x) (z i)) where
  top X := by simp only [SpMap.sp_top]; exact pick (fun _ w => _) (fun _ => (e.cut X).top)
  bot X := by simp only [SpMap.sp_bot]; exact pick (fun _ w => _) (fun _ => (e.cut X).bot)
  inc a x y h := pick (fun j w => T.map a (e.rep ((g j).sp x) w) ≤ e.rep ((g j).sp y) w)
    fun j => by
      filter_upwards [e.map a ((g j).sp x),
        (e.cut _).le_iff (P.map a ((g j).sp x)) ((g j).sp y)] with w hm he
      rw [← hm]
      exact he.mpr ((g j).inc a h)
  cyl Y _ x := by
    simp only [Spec.sp_cyl]
    exact pick (fun j w => e.rep (P.ten.cyl Y ((g j).sp x)) w =
      T.ten.cyl Y (e.rep ((g j).sp x) w)) fun j => e.cyl Y _
  rank x := pick (fun j w => rk (e.rep ((g j).sp x) w) = rk x) fun j =>
    ((e.cut _).rank ((g j).sp x)).mono fun _ h => h.trans ((g j).rk_sp _)

end EvSpec
end OAI.NumberTheory.Langlands.WireSys
