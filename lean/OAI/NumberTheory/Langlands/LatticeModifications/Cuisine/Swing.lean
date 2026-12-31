module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Still
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Backing
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Spindle
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Honors
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

@[expose] public section

/-!
# Reel after loading

Now the different-pin version. Bring the swappable-path wage laws into play by
exhibiting currents at all vertices of the loaded flight, simultaneously
and natural for all the edges. Use dynamic hauls so each vertex gives a
hardy path (stable to early extra payload).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Cube Tide
open scoped Ac

variable {I : Type} {M : Machine I} [Serre.Available.{0}]

/-- Mobile-supporting infrastructure. -/
structure Reel (s : Station I) (v : Viewer M) : Prop extends Still s v where
  ne : s.F.Nonempty
  fits {x} {a : Batch M.N} : Swarm s x a → (plank s.U v.lamp).ok (glow v.lamp a)

namespace Reel

abbrev Path (s : Station I) (p : Lamps M) (y : Qty) :=
  Current s p True (Swarm s y)

variable {s : Station I} {v : Viewer M}
variable (k : Reel s v)
include k

lemma line {x c c'} {a b : Sack M} {F} {f : Tape M a.box b.box}
    (w : s.F.White x) (l : a.Sailed s x c) (r : b.Sailed s x c')
    (arc : Haul.Arc s F a b f) :
    ∃ i, Path s v.lamp x a.box b.box i ∧ i.hom = mealMap s.U v.lamp f := by
  have n := (arc.floats k.aboard w l.near r.near).neutral
    (fun i => (k.aboard.full i).toGood)
  have h := Sponge.hardy_of_arc arc k.aboard k.ne w l.near r.near
  have iso := k.calibrated (k.fits (l.swarm w)) (k.fits (r.swarm w)) f n
  exact ⟨iso.iso,.edge (l.swarm w) (r.swarm w) ⟨f,rfl,fun _ => h⟩,rfl⟩

lemma loaded {x y c} {a b : Sack M} {F} {f : Tape M a.box b.box} {Y d}
    (ha : a.Valid s x c) (hb : b.Valid s x c)
    (arc : Haul.Arc s F a b f) (reserve : F Y)
    (al : Allowed s.U s.K s.F Y) (sp : RoleSpare s.U Y)
    (hd : Sack.Load s Y y d) (w : s.F.White (x+y)) :
    ∃ i, Path s v.lamp (x+y) (a.box.mul d) (b.box.mul d) i ∧
      i.hom = mealMap s.U v.lamp (f.wr d) := by
  have l := ha.sailed k.aboard.pad
  have r := hb.sailed k.aboard.pad
  obtain ⟨_,m,j⟩ := hd.freight al sp
  have z := arc.mono reserve hd.reserve
  exact k.line w
    (l.wr j (arc.left z) (l.near.plus_approach m))
    (r.wr j (arc.right z) (r.near.plus_approach m))
    (arc.wr l.clean r.clean j z)


variable {n : ℕ}

def Lines (s : Station I) (p : Lamps M) (y : Vtx n → Qty) (B C : Box M n) :=
  ∃ i : ∀ t, IsoA (meal s.U p (B.obj t)) (meal s.U p (C.obj t)),
    (∀ t, Path s p (y t) (B.obj t) (C.obj t) (i t)) ∧
    ∀ t u e, mealMap s.U p (B.edge t u e) ≫ₐ (i u).hom =
      (i t).hom ≫ₐ mealMap s.U p (C.edge t u e)

section
omit k

variable {p : Lamps M} {y : Vtx n → Qty} {A B C : Box M n}

lemma Lines.symm (h : Lines s p y A B) : Lines s p y B A := by
  obtain ⟨i,x,w⟩ := h
  refine ⟨_,fun t => (x t).symm,fun t u e => ?_⟩
  have l := (i t).hom_seq_eq_iff.mp (w t u e).symm
  rw [l, ← Mor.seq_assoc]
  exact ((i u).seq_hom_eq_iff.mp rfl).symm

lemma Lines.trans (h : Lines s p y A B) (g : Lines s p y B C) : Lines s p y A C := by
  obtain ⟨i,x,w⟩ := h
  obtain ⟨j,y,k⟩ := g
  refine ⟨_,fun t => (x t).trans (y t),fun t u e => ?_⟩
  change _ ≫ₐ ((i u).hom ≫ₐ (j u).hom) = (_ ≫ₐ _) ≫ₐ _
  rw [← Mor.seq_assoc,w,Mor.seq_assoc,k,Mor.seq_assoc]

end

lemma lines [Haul.Ready] {φ : Flight M n} {u x m m' c a b}
    (valid : φ.Valid s u) (hc : 0 < c)
    (ha : Wage.Placed s φ m x c a) (hb : Wage.Placed s φ m' x c b) :
    Lines s v.lamp (rates x u) (φ.box v a) (φ.box v b) := by
  obtain ⟨⟨_,l⟩,d,bef⟩ := ha
  obtain ⟨⟨_,r⟩,d',bef'⟩ := hb
  have w t := (k.floats valid l d bef t).white
  obtain ⟨R,bank,clear⟩ := k.clearance φ
  have usa := valid.setup.usage
  have hauls := Haul.Ready.law k.aboard _
    usa.toAllowed ⟨usa.spare.roleSpare,usa.regular⟩ R bank (x := x) (c := c)
  have path := (hauls _ _ l.tied_valid r.tied_valid _ _
    (l.tied_fits hc d bef) (r.tied_fits hc d' bef')).2 l.tall (.inl r.tall)
  suffices ∀ {i j}, Haul.Pull s x c φ.all R (fun _ => True) i j →
      Lines s v.lamp (rates x u) (φ.box v i.box) (φ.box v j.box)
    from this path
  intro i j p
  induction p with
  | step _ f l _ r _ uses _ arc res =>
    choose i p eq using fun t => k.loaded l r arc res usa.toAllowed
      usa.spare.roleSpare (k.loads valid t) (w t)
    refine ⟨i,p,fun t u e => ?_⟩
    rw [eq,eq,← mealMap_seq _ _ (k.fits (p u).ends.1),
      ← mealMap_seq _ _ (k.fits (p t).ends.2)]
    exact mealMap_congr _ (clear f uses t u e)
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh


end Reel
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

/-!
# Cross-pin mobility

Now that we have found simultaneous hardy paths, the only preservation
laws needed are at their endpoints (not at the intervening vertices).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage

open PIT Supply Cube Tide
open scoped Ac

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
variable {Z : Type} [GeneralizedBooleanAlgebra Z]

structure Swing (s : Station I) (v : Viewer M) (w : Wage s.U v.lamp Z) : Prop where
  ci : s.U.CI
  seats : w.Seats s
  reel : Reel s v
  zip {x b a y m c a' y' m' i} :
    w.pose x b → Swell M s x a y m c → Swell M s x a' y' m' c →
      Reel.Path s v.lamp x a a' i → w.Match x b x b i.hom

variable [Haul.Ready] {s : Station I} {v : Viewer M} {w : Wage s.U v.lamp Z}

lemma Swing.mobile (h : w.Swing s v) : w.Mobile s v := by
  have := h.ci
  intro u g n φ m step valid test k x b pose c a A
  rcases A.1.choose_spec.mass_nn.eq_or_lt with e | e
  · subst c
    exact h.seats.works_zero h.reel.floats valid step pose A
  obtain ⟨_,B,l⟩ := test x b pose c e
  obtain ⟨_,p,sq⟩ := h.reel.lines valid e B A
  apply Honors.congr l _ sq
  intro t
  exact h.zip (step.repeat_pose pose _)
    (h.reel.floats valid B.1.choose_spec B.2.1 B.2.2 t)
    (h.reel.floats valid A.1.choose_spec A.2.1 A.2.2 t)
    (p t)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage

/-!
# Riding via switch
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Stereo Emission Tide

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {T : Theme I} {x : Years K T}
variable {U : UFrame I} {m : T.Records} {F G H : Face} {u : Twin}
variable {p : x.Buttons} {s : ℕ → ℕ}
variable [Serre.Available.{0}]
variable {Z : Type} {r : Recipe U (x.lamp m) Z} {wide : Qty → Prop}

abbrev Toss (m : T.Records) (F : Face) (r : Recipe U (x.lamp m) Z) (wide : Qty → Prop) :=
  Switch (m.station U F) r wide True (Swarm (m.station U F))

lemma toss_pair (a : Primed U p s F m) (k : Switching (m.station U F) u r wide) :
    Toss m F r wide :=
  Switch.mono k (fun _ => id) id (fun _ _ h => a.calories.choose_spec.1.tandem h _ _)

variable [Crosswind] [Haul.Ready]

lemma reel (a : Primed U p s F m) : Reel (m.station U F) (x.viewer m) :=
  ⟨backed_still a,a.age.choose_spec.nonempty,a.calories.choose_spec.1.hasRoom⟩

variable [GeneralizedBooleanAlgebra Z]

lemma bare_mobile (a : Primed U p s F m)
    (h : Wage.Seats (m.station U F) (r.wage wide))
    (k : Toss m F r wide) :
    Wage.Mobile (m.station U F) (x.viewer m) (r.wage wide) := by
  refine Wage.Swing.mobile ⟨backed_ci a,h,reel a,?_⟩
  intro y b B w n c B' w' n' i pose l r path
  refine ⟨h.full pose l,h.full pose r,i.hom_isIso,k pose.1 l r path,?_⟩
  change i.hom.push ⊤ = ⊤
  rw [Mor.push_top,i.hom_epic.range]

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
