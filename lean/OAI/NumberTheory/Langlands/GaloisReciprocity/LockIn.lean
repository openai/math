module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.OnAir
public import OAI.NumberTheory.Langlands.ScreenPP
public import OAI.NumberTheory.Langlands.RankPP.RankExchange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
public import OAI.NumberTheory.Langlands.RankUL
import OAI.NumberTheory.Langlands.ULExist
import OAI.NumberTheory.Langlands.RankUL.ULComplete
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Certifying a pitch or channel by ranks and pre-meets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet

theorem lock_in {S T : RankPP Mat}
    (e : ∀ {a}, S.pred a → T.pred a)
    (top : ∀ {a}, e (⊤ : S.pred a) = ⊤)
    (rank : ∀ {a} (x : S.pred a), rk (e x) = rk x)
    (pre : ∀ {a b} (f : Mor a b) x y,
      e (x ⊓ S.pre f y) = e x ⊓ T.pre f (e y)) :
    ∃ j : S.Emb T, ∀ {a} (x : S.pred a), j x = e x := by
  have inf {a} (x y : S.pred a) : e (x ⊓ y) = e x ⊓ e y := by
    simpa only [PP.pre_aid] using pre (aid a) x y
  have mono {a} {x y : S.pred a} (h : x ≤ y) : e x ≤ e y := by
    rw [← inf_eq_left, ← inf, inf_eq_left.mpr h]
  have pull {a b : Mat} (f : Mor a b) y : e (S.pre f y) = T.pre f (e y) := by
    simpa only [top_inf_eq,top] using pre f ⊤ y
  have bot {a} : e (⊥ : S.pred a) = ⊥ := by
    symm
    exact eq_of_le_of_rk_ge bot_le (by rw [rank,S.rk_bot,T.rk_bot])
  have push {a b : Mat} (f : Mor a b) x y :
      e (S.map f x ⊔ y) = T.map f (e x) ⊔ e y := by
    symm
    refine eq_of_le_of_rk_ge (sup_le ?_ (mono le_sup_right)) ?_
    · rw [PP.map_le_iff, ← pull]
      exact mono (by rw [← PP.map_le_iff]; exact le_sup_left)
    · have k := T.rk_exchange f (e x) (e y)
      rw [← pre,rank,rank,rank, ← S.rk_exchange f] at k
      rw [rank, add_left_cancel k]
  refine ⟨⟨⟨e,top,bot,?_,inf,?_,pull⟩,rank⟩,fun _ => rfl⟩
  · exact fun x y => by simpa only [PP.map_aid] using push (aid _) x y
  · exact fun f x => by simpa only [bot,sup_bot_eq] using push f x ⊥

namespace Broadcast
variable {L : ℝ} {f : Fixture L} {v : Venue f} {t : Terrain} {D : Desk t}
  (b : Broadcast v D) (X : t.Frame L) (w : ℝ) (p : Nat.Primes) (l r : ℝ)
  {a c : Mat}

abbrev red : RankPP Mat := redPPView (v.B.P.place p) l r (b.T.S X w)

def wave (x : D.F.pred a) : (b.red X w p l r).pred a :=
  v.B.P.sp p l r ((b.T.array a).S X w) (b.showAt.glyph x X w)

def noise (u : Mor a c) (x : D.F.pred a) (y : D.F.pred c) : ℝ :=
  (v.B.P.spec p).excessMap l r ((b.T.array a).S X w) ((b.T.array c).S X w)
    ((b.T.S X w).objArrayMat u) (b.showAt.glyph x X w) (b.showAt.glyph y X w)

lemma wave_top : b.wave X w p l r (⊤ : D.F.pred a) = ⊤ := by
  have e : b.showAt.glyph (⊤ : D.F.pred a) X w = ⊤ := (b.showAt.generic X w).app_top
  rw [wave,e]
  exact b.valid.places.sp_top trivial l r _

lemma wave_rank (x : D.F.pred a) :
    rk (b.wave X w p l r x) = Arith.width l r * X.val.mass * rk x := by
  have z := b.valid.places.rk_sp (p := p) trivial l r _ (b.showAt.glyph x X w)
  rw [b.laws.rank,b.unit,one_mul] at z
  exact z.trans (by ring)

lemma wave_sf (hp : p ∈ t.good) (le : l ≤ r) (x : D.S.pred a) :
    b.wave X w p l r (D.sf x) = b.showAt.ink ⟨p,hp⟩ x 0 X w l r :=
  ((b.laws.warm.for_ink ⟨p,hp⟩ x).zero trivial le).symm

lemma wave_premeet (u : Mor a c) (x : D.F.pred a) (y : D.F.pred c) :
    let z := b.wave X w p l r (x ⊓ D.F.pre u y)
    let k := b.wave X w p l r x ⊓ (b.red X w p l r).pre u (b.wave X w p l r y)
    z ≤ k ∧ rk k - rk z = b.noise X w p l r u x y := by
  let A := (b.T.array a).S X w
  let C := (b.T.array c).S X w
  let i : Mor A.obj C.obj := (b.T.S X w).objArrayMat u
  let X₁ := b.showAt.glyph x X w
  let X₂ := b.showAt.glyph y X w
  let Z := b.showAt.glyph (x ⊓ D.F.pre u y) X w
  let P := v.B.P
  have eq : Z = X₁ ⊓ (A.map C i).pull X₂ := by
    let e := b.showAt.generic X w
    exact (e.app_inf x _).trans (congrArg (_ ⊓ ·) (e.app_pre u y))
  constructor
  · change P.sp p l r A Z ≤ P.sp p l r A X₁ ⊓
      ((P.reduce p l r).map i).pull (P.sp p l r C X₂)
    rw [eq]
    refine le_inf (b.valid.places.sp_mono trivial _ _ _ inf_le_left) ?_
    exact Mor.push_le_iff.mp (b.valid.places.push_sp_le trivial l r i
      (Mor.push_le_iff.mpr inf_le_right))
  · change _ - rk (v.B.P.sp p l r A Z) = (v.B.P.spec p).excessMap l r A C i X₁ X₂
    rw [eq, b.valid.places.rk_sp trivial, Arith.Specialization.excessMap,
      Arith.Place.len, b.valid.places.weight trivial, div_one]
    rfl

lemma noise_nonneg (u : Mor a c) (x : D.F.pred a) (y : D.F.pred c) :
    0 ≤ b.noise X w p l r u x y :=
  (b.wave_premeet X w p l r u x y).2 ▸
    sub_nonneg.mpr (rk_mono (b.wave_premeet X w p l r u x y).1)
end Broadcast

open Filter
open scoped Topology
variable {I : Type} (U : UFrame I)
  {S : I → PP Mat} (L : ∀ i, (S i).Length ℝ)

structure Speaker where
  room : Palette
  lift : RankUL U L room.toRankPP

namespace Speaker

lemma start [U.CI] (D : Palette) (m : ∀ i, (L i).Mono)
    (top : ∀ a, Tendsto (fun i => L i (⊤ : (S i).pred a)) U.f
      (𝓝 (rk (⊤ : D.pred a)))) :
    Nonempty (Speaker U L) := by
  have b : RankUL.Bdd U L := fun a => ⟨_, (top a).eventually
    (ge_mem_nhds (lt_add_one _))⟩
  have : RankQuotients.{0} := rankQuotients
  obtain ⟨T,⟨j⟩⟩ := b.exists_ul m
  have e := tendsto_nhds_unique (j.tendsto_len _) (top Mat.one)
  rw [j.cls_top] at e
  refine ⟨⟨⟨⟨T, e.trans ?_⟩, j.complete⟩, j⟩⟩
  simp

variable {U L} {a : Mat} (s : Speaker U L)

lemma rank (x : ∀ i, (S i).pred a) {c}
    (h : Tendsto (fun i => L i (x i)) U.f (𝓝 c)) :
    rk (s.lift.cls x) = c :=
  tendsto_nhds_unique (s.lift.tendsto_len _) h


lemma encode {D : RankPP Mat} (e : ∀ {a}, D.pred a → ∀ i, (S i).pred a)
    (top : ∀ {a} i, e (⊤ : D.pred a) i = ⊤)
    (rank : ∀ {a} (x : D.pred a), Tendsto (fun i => L i (e x i)) U.f (𝓝 (rk x)))
    (pre : ∀ {a b} (f : Mor a b) x y,
      let z := e (x ⊓ D.pre f y)
      let k := fun i => e x i ⊓ (S i).pre f (e y i)
      (∀ i, z i ≤ k i) ∧ Tendsto (fun i => L i (k i) - L i (z i)) U.f (𝓝 0)) :
    ∃ j : D.Emb s.room.toRankPP, ∀ {a} (x : D.pred a), j x = s.lift.cls (e x) := by
  refine lock_in _ (fun {a} => ?_) (fun x => s.rank _ (rank x)) ?_
  · rw [show e (⊤ : D.pred a) = _ from funext top, s.lift.cls_top]
  intro a b f x y
  rw [← s.lift.cls_pre, ← s.lift.cls_inf]
  have h := pre f x y
  refine eq_of_le_of_rk_ge (s.lift.cls_le (Eventually.of_forall h.1)) ?_
  exact (sub_eq_zero.mp (tendsto_nhds_unique
    ((s.lift.tendsto_len _).sub (s.lift.tendsto_len _)) h.2)).le

end Speaker

end OAI.NumberTheory.Langlands.GaloisReciprocity
