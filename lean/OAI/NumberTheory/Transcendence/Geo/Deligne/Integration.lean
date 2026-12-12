module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Diagonal
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Joint
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedTower

/-!
# Transporting purity

Given diagrams of complexes indexed by J, call an *integrator* a
sufficiently exact functor from diagrams to complexes.
Applying décalage and then an integrator to diagrams of weight-filtered
complexes, we obtain cohomological weight towers. We prove the transfer
lemma for purity, using the diagonal and block-matrix tricks.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function Filter

namespace OAI.NumberTheory.Transcendence.Deligne

open Cx (NatX)

universe u v

structure Integrator (J : Type*) [Category* J] where
  obj : (J ⥤ Cx.{u}) → Cx.{v}
  map {A B} (f : NatX A B) : obj A ⟶ₖ obj B
  map_id (A) : map (.id A) = .id _
  map_comp {A B C} (f : NatX B C) (g : NatX A B) : map (f.comp g) = (map f).comp (map g)
  map_add {A B} (f g : NatX A B) : map (f+g) = map f + map g
  qiso {A B} {f : NatX A B} : f.Qiso → (map f).Qiso
  exact {A B C} {f : NatX A B} {g : NatX B C} :
    (∀ i, Cx.ShortExact (f.app i) (g.app i)) → Cx.ShortExact (map f) (map g)
  bounded (n : ℤ) : ∃ m, ∀ {A B} (f : NatX A B),
    (∀ i j, j ≤ m → Bijective ((f.app i).f j)) → Bijective ((map f).H n)

variable {J : Type*} [Category* J]

namespace Integrator

lemma h_bounded {X : Cx} {Y : Cx} (f : X ⟶ₖ Y) (n : ℤ)
    (h : ∀ i ≤ n+1, Bijective (f.f i)) : Bijective (f.H n) := by
  constructor
  · rw [Cx.Hom.H_inj_iff]
    rintro x _ ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := (h _ (by omega)).2 z
    exact ⟨w, (h _ (by omega)).1 ((f.comm _ w).symm.trans hz)⟩
  · rw [Cx.Hom.H_surj_iff]
    intro y hy
    obtain ⟨x,rfl⟩ := (h _ (by omega)).2 y
    exact ⟨x,(h _ le_rfl).1 (by rw [← f.comm, hy.d_zero, map_zero]),by simp⟩

def eval (i : J) : Integrator J where
  obj A := A.obj i
  map f := f.app i
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  qiso h := h i
  exact h := h i
  bounded n := ⟨_, fun _ h => h_bounded _ n (h i)⟩

variable (I : Integrator J)

abbrev H (n : ℤ) (A : J ⥤ Cx) := (I.obj A).H n

abbrev hmap {A B} (f : NatX A B) (n : ℤ) : I.H n A →+ I.H n B :=
  (I.map f).H n

lemma hmap_comp {A B C} (f : NatX B C) (g : NatX A B) (n) :
    I.hmap (f.comp g) n = (I.hmap f n).comp (I.hmap g n) := by
  rw [hmap,I.map_comp,Cx.Hom.comp_H]

lemma hmap_square {A B C D}
    {f : NatX A B} {g : NatX C D} {a : NatX A C} {b : NatX B D}
    (e : b.comp f = g.comp a) (n) (x) :
    I.hmap b n (I.hmap f n x) = I.hmap g n (I.hmap a n x) := by
  simp only [← AddMonoidHom.comp_apply, ← I.hmap_comp, e]

lemma hmap_id (n A) :
    I.hmap (.id A) n = .id _ := by
  rw [hmap,I.map_id,Cx.Hom.id_H]

lemma hmap_add {A B} (f g : NatX A B) (n) :
    I.hmap (f+g) n = I.hmap f n + I.hmap g n := by
  rw [hmap,I.map_add,Cx.Hom.add_H]

@[implicit_reducible] def HF (n : ℤ) : (J ⥤ Cx) ⥤ AddCommGrpCat where
  obj := I.H n
  map f := ConcreteCategory.ofHom (I.hmap (.ofNatTrans f) n)
  map_id _ := congrArg ConcreteCategory.ofHom (I.hmap_id ..)
  map_comp f g := congrArg ConcreteCategory.ofHom
    (I.hmap_comp (.ofNatTrans g) (.ofNatTrans f) _)

instance (n) : (I.HF n).Additive where
  map_add {_ _ f g} := congrArg ConcreteCategory.ofHom
    (I.hmap_add (.ofNatTrans f) (.ofNatTrans g) n)

lemma acyclic (A : J ⥤ Cx) (h : ∀ i n, Subsingleton ((A.obj i).E n)) :
    (I.obj A).Acyclic := by
  have e : (𝟙 A) = 0 := by ext i n; exact (h _ _).elim ..
  intro n
  have := congrArg (I.HF n).map e
  rw [(I.HF n).map_id, (I.HF n).map_zero] at this
  exact ⟨fun x y => (ConcreteCategory.congr_hom this x).trans
    (ConcreteCategory.congr_hom this y).symm⟩

/-! ### Towers before and after décalage -/

@[implicit_reducible] def raw (X : WDiag J) : WTower where
  tot n := I.H n X.tot
  W w n := I.H n (X.W w)
  gr w n := I.H n (X.gr w)
  inc w := I.hmap (X.inc w)
  up w := I.hmap (X.up w)
  π w := I.hmap (X.π w)
  δ w := (I.exact (X.exact w)).δ
  les w := (I.exact (X.exact w)).les
  inc_up _ _ _ := by rw [← AddMonoidHom.comp_apply, ← I.hmap_comp, X.inc_up]

variable {X Y Z : WDiag J}

@[implicit_reducible] def rawMap (f : X ⟶ Y) : (I.raw X).Hom (I.raw Y) where
  tot := I.hmap f.tot
  W w := I.hmap (f.W w)
  gr w := I.hmap (f.gr w)
  inc w := I.hmap_square (f.inc_comm w).symm
  up w := I.hmap_square (f.up_comm w).symm
  π w := I.hmap_square (f.π_comm w).symm
  δ w _ _ := (I.exact (X.exact w)).naturality (I.exact (Y.exact w))
    (I.map (f.W (w-1))) (I.map (f.W w)) (I.map (f.gr w))
    (by rw [← I.map_comp, ← I.map_comp, f.up_comm])
    (by rw [← I.map_comp, ← I.map_comp, f.π_comm])

@[implicit_reducible] def tower (X : WDiag J) := I.raw X.dec

@[implicit_reducible] def towerMap (f : X ⟶ Y) : (I.tower X).Hom (I.tower Y) :=
  I.rawMap f.dec

lemma tower_tot (f : X ⟶ Y) (n) : (I.towerMap f).tot n = I.hmap f.tot n := rfl

lemma raw_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    I.rawMap (f ≫ g) = (I.rawMap g).comp (I.rawMap f) :=
  WTower.Hom.ext (funext fun n => I.hmap_comp g.tot f.tot n)
    (funext fun w => funext fun n => I.hmap_comp (g.W w) (f.W w) n)
    (funext fun w => funext fun n => I.hmap_comp (g.gr w) (f.gr w) n)

lemma regular (h : X.Positive) : (I.tower X).Regular where
  bot w hw := I.acyclic (X.dec.W w) (fun i => (h i).dec_bot w hw)
  eventual n := by
    obtain ⟨m,hm⟩ := I.bounded n
    exact (eventually_ge_atTop (2*m+3)).mono fun w hw =>
      hm (X.dec.inc w) (fun i j hj => (h i).dec_high w j (by omega))


/-! ### Transfer -/

lemma diagonal_gr (w) (f : X ⟶ Y)
    (h : ∀ i n, Bijective (((f.gr (w-n)).app i).H n))
    (n : ℤ) :
    Bijective ((I.towerMap f).gr w n) := by
  refine I.qiso (f := f.dec.gr w) ?_ n
  exact fun i => (f.app i).qiso_dec_gr w (h i)

lemma iso (hx : X.Positive) (hy : Y.Positive) (f : X ⟶ Y)
    (h : ∀ m, (f.gr m).Qiso) :
    (I.towerMap f).Iso :=
  (I.towerMap f).iso (I.regular hx) (I.regular hy)
    (fun w => I.diagonal_gr w f (fun i n => h _ i n))

lemma tower_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    I.towerMap (f ≫ g) = (I.towerMap g).comp (I.towerMap f) := by
  have h : (f ≫ g).dec = f.dec ≫ g.dec := WDiag.decF.map_comp f g
  unfold towerMap
  rw [h]
  exact I.raw_comp ..

variable {F G L T C : WDiag J} (f : F ⟶ L) (g : G ⟶ L)
    (t : T ⟶ L) (c d : T ⟶ C)

lemma diagonal_joint (w : ℤ)
    (h : ∀ i n, Joint (((f.gr (w-n)).app i).H n) (((g.gr (w-n)).app i).H n)
      (((t.gr (w-n)).app i).H n) (((c.gr (w-n)).app i).H n) (((d.gr (w-n)).app i).H n))
    (n : ℤ) :
    Joint ((I.towerMap f).gr w n) ((I.towerMap g).gr w n)
      ((I.towerMap t).gr w n) ((I.towerMap c).gr w n) ((I.towerMap d).gr w n) := by
  have ht := I.diagonal_gr w t (fun i j => (h i j).bijective_t) n
  refine (Joint.iff_matrix f g t c d (WDiag.decF ⋙ WDiag.grF w ⋙ I.HF n) ht).mpr
    (I.diagonal_gr w (Joint.matrix f g t c d) ?_ n)
  intro i j
  exact (Joint.iff_matrix f g t c d (WDiag.grF (w-j) ⋙ (eval i).HF j)
    (h i j).bijective_t).mp (h i j)

end Integrator
end OAI.NumberTheory.Transcendence.Deligne
