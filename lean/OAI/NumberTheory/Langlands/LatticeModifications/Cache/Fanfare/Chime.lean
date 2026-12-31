module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plop
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Voucher
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-! # Scalar compatibility on Voucher legs -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT Freight

section

variable {I : Type} {M : Machine I}

lemma toll_plop (s : Blip M.bench) {p} (f : Tape M p p) (v)
    (h : ∀ i, f.fire i = (M.bench i).A.impulse (s i) (M.value p i)) :
    toll f v = plop M s (load p v) := by
  unfold toll plop
  exact congrArg _ (funext fun i => by
    rw [h]
    exact (M.bench i).A.impulse_wl _ _ _)

lemma haul_plop (s : Blip M.bench) (p v) :
    haul p (plop M s v) = plop M s (load p v) := by
  funext i
  unfold haul plop Shoot.val Shoot.fromWire Ent.ofEq
  erw [Car.whiskR_regrade, Car.whiskR_pure, Active.impulse_wr]
  rfl

lemma Arrow_ext {H : Hedge M} {a b} (f g : H.Arrow a b) (e : f.shoot = g.shoot) : f = g := by
  cases f; cases g; cases e; rfl

end

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
variable {h : Perch x U F G m}

lemma drive_plop [Rollout.Tools] {s : Blip (x.machine m).bench}
    (hs : Hush h.hedgeX s) (o : h.hedgeX.Open) (v : h.seed) (p) (i : I) :
    (h.drive (v := v) (w := v) (hs.sound o _) p p (MX.id _ _)).fire i =
      ((x i).bench).A.impulse (s i) ((x.machine m).value (Trolley.wx h v p) i) := by
  dsimp only [Perch.drive]
  erw [MX.wl_id, MX.seq_id]
  exact plop_fire (x.machine m) s v.grain i (h.billX.stamp.batch i) (p.val.box i)

variable {M : Type} {a : h.Hull M}

lemma cross_id (v : h.seed) (e : h.Edge v v) (p) :
    a.cross e (h.program.arrow p p (MX.id _ _)) =
      (a.SAt p).src.h.map (h.runEdge e) := by
  unfold Perch.Hull.cross
  erw [h.program.arrow_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

variable [GeneralizedBooleanAlgebra M] {t : Trolley h M} (b : t.Voucher a)
  {v : h.seed} {s : Blip (x.machine m).bench}
  (hs : Hush h.hedgeX s) (o : h.hedgeX.Open)

lemma chimeX {q} (hq : t.HotY q) :
    (a.T q).src.h.map (h.runEdge (v := v) (w := v) (hs.sound o _)) ≫
        (b.X v q hq).iso.hom =
      (b.X v q hq).iso.hom ≫
        Stand.mapGrain h.ex U F m (b.X v q hq).here (b.X v q hq).here (hs.sound o _) := by
  obtain ⟨r, hr, i⟩ := b.moveX (v := v) (w := v) hq (hs.sound o _)
  have er : r = hs.sound o _ := Arrow_ext _ _ (hr.trans (haul_plop s _ _))
  cases er
  exact i

lemma chimeY [Rollout.Tools] {p} (hv : t.HotX v p)
    (ht : Hush h.hedgeY s) (ot : h.hedgeY.Open) :
    (a.SAt p).src.h.map (h.runEdge (v := v) (w := v) (hs.sound o _)) ≫
        (b.Y v p hv).iso.hom =
      (b.Y v p hv).iso.hom ≫
        Stand.mapGrain h.ey U G m (b.Y v p hv).here (b.Y v p hv).here (ht.sound ot _) := by
  obtain ⟨r, hr, i⟩ := b.moveY hv hv (hs.sound o _) (.id _)
  have er : r = ht.sound ot _ := Arrow_ext _ _
    (hr.trans (toll_plop s _ _ (drive_plop hs o v p)))
  cases er
  rw [cross_id] at i
  exact i

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
