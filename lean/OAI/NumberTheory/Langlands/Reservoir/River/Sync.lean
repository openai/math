module
public import OAI.NumberTheory.Langlands.WaterwayChime
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Echo
public import OAI.NumberTheory.Langlands.Bay
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Price.Display

/-! Travel with periods: synchronization, echoes, and sound/tight transfer. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir.River
open scoped Ac
open LatticeModifications Bench Thread Filter
open ArithmeticShtukas.Sleeve _root_.CategoryTheory DG
variable {I : Type} {R : River I} {U : UFrame I}

section
variable {A B : Type} [Category.{0} A] [Category.{0} B] {X Y Z : A}

/-- Conjugacy. -/
def Turn (f : X ⟶ X) (g : Y ⟶ Y) : Prop :=
  ∃ e : Y ≅ X, g ≫ e.hom = e.hom ≫ f

variable {f : X ⟶ X} {g : Y ⟶ Y} {k : Z ⟶ Z}

lemma Turn.symm (h : Turn f g) : Turn g f := by
  obtain ⟨e, t⟩ := h
  exact ⟨e.symm, by simp [← cancel_mono e.hom, t]⟩

lemma Turn.trans (a : Turn f g) (b : Turn g k) : Turn f k := by
  obtain ⟨e, t⟩ := a
  obtain ⟨i, s⟩ := b
  refine ⟨i ≪≫ e, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, s, Category.assoc, t, Category.assoc]

lemma Turn.map (h : Turn f g) (F : A ⥤ B) : Turn (F.map f) (F.map g) := by
  obtain ⟨e, t⟩ := h
  refine ⟨F.mapIso e, ?_⟩
  rw [Functor.mapIso_hom, ← F.map_comp, t, F.map_comp]

lemma Turn.zero [Limits.HasZeroMorphisms A] (h : Turn f g) (z : f = 0) : g = 0 := by
  obtain ⟨e, t⟩ := h
  rw [← cancel_mono e.hom, t, z]
  simp

lemma Turn.pow (h : Turn f g) (n : ℕ) : Turn (power f n) (power g n) := by
  obtain ⟨e, t⟩ := h
  exact ⟨e, power_sq t n⟩

lemma turn_iso {F G : A ⥤ B} (e : F ≅ G) (f : X ⟶ X) :
    Turn (F.map f) (G.map f) := ⟨e.symm.app X, e.inv.naturality f⟩
end

section
variable {A : TriCat.{0}} {X Y : A} {f : X ⟶ X} {g : Y ⟶ Y}
lemma Turn.cost (h : Turn f g) (P : Price A) : P.cost f = P.cost g := by
  obtain ⟨e, t⟩ := h
  exact (congrArg Prod.fst (echo_square P e e t)).symm
lemma Turn.echo (h : Turn f g) (P : Price A) : echoes P f = echoes P g := by
  obtain ⟨e, t⟩ := h
  exact (echoes_conj P e t).symm
end

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
  (s : Performance A (R.thread U))
  (t : Performance B (R.thread U))

def Sync (F : A.Obj ⥤ B.Obj) : Prop :=
  ∀ (d : Width) (X : A.Obj), Turn (F.map (s.ripple (R.bell U d).g X))
    (t.ripple (R.bell U d).g (F.obj X))

lemma sync_mod (F : A.Obj ⥤ B.Obj) [F.Additive]
    (e : s.action.ModData t.action (acFunctor F)) : Sync s t F := by
  intro d X
  let x := A.triCat.pack X
  let b := R.bell U d
  refine ⟨(e.move x b.a).untri, ?_⟩
  have h := e.natural (aid x) b.g
  rw [AF.map_aid] at h
  exact h

lemma turn_ripple (d : Width) {X Y} (i : X ≅ Y) :
    Turn (s.ripple (R.bell U d).g X) (s.ripple (R.bell U d).g Y) :=
  ⟨(s.actor _).h.mapIso i.symm, ((R.bell U d).buzz s).naturality i.inv |>.symm⟩

variable {s t} {u : Performance C (R.thread U)}
 {F F' : A.Obj ⥤ B.Obj} {G : B.Obj ⥤ C.Obj}

lemma Sync.iso (h : Sync s t F) (i : F ≅ F') : Sync s t F' :=
  fun d X => (turn_iso i _).symm.trans ((h d X).trans (turn_ripple t d (i.app X)))

lemma Sync.comp (h : Sync s t F) (j : Sync t u G) : Sync s u (F ⋙ G) :=
  fun d X => ((h d X).map G).trans (j d _)

def Rings (s : Performance A (R.thread U)) (t : Performance B (R.thread U))
    (Q : Price B.triCat) (F : A.Obj ⥤ B.Obj) : Prop :=
  ∀ d X, echoes Q (F.map (s.ripple (R.bell U d).g X)) =
    echoes Q (t.ripple (R.bell U d).g (F.obj X))

lemma Sync.rings (h : Sync s t F) (Q : Price B.triCat) : Rings s t Q F :=
  fun d X => Turn.echo (h d X) Q

variable {Q : Price B.triCat} {N : Price C.triCat}

lemma Rings.iso (h : Rings s t Q F) (i : F ≅ F') : Rings s t Q F' :=
  fun d X => ((turn_iso i _).symm.echo Q).trans
    ((h d X).trans ((turn_ripple t d (i.app X)).echo Q))

lemma Rings.showing (j : Rings t u N G) (e : Q.Display N G) :
    Rings s t Q F ↔ Rings s u N (F ⋙ G) := by
  constructor
  · intro h d X
    exact (echoes_display e _).trans
      ((h d X).trans ((echoes_display e _).symm.trans (j d _)))
  · intro h d X
    exact (echoes_display e _).symm.trans
      ((h d X).trans ((j d _).symm.trans (echoes_display e _)))

lemma Rings.pre (j : Rings t u N G) (h : Sync s t F) : Rings s u N (F ⋙ G) :=
  fun d X => (((h d X).map G).echo N).trans (j d _)

end OAI.NumberTheory.Langlands.Reservoir.River
end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir.River
open scoped Ac
open LatticeModifications Bench Thread Filter
open ArithmeticShtukas.Sleeve _root_.CategoryTheory DG
variable {I : Type} {R : River I} {U : UFrame I}

variable {κ : Type} {L : Lab κ} {z : κ → ℂ} {V : L.Venue}
variable {s : Performance V.C (R.thread U)}

section
variable {A : TriCat.{0}} {P : Price A} {t : Loom P} {d : Width} {X Y : A} {n : ℕ}
lemma tight_move (h : t.Tight d n X) (i : X ≅ Y) : t.Tight d n Y where
  bound e := ((t.fee_K e).iso i).symm.trans_le (h.bound e)
  phase := ⟨fun _ e => P.high_iso (h.phase.1 e) i, P.low_iso h.phase.2 i⟩
  nil :=
    let r : Turn ((t.g d).app X) ((t.g d).app Y) :=
      ⟨(t.T d).mapIso i.symm, ((t.g d).naturality i.inv).symm⟩
    (r.pow n).zero h.nil
end

variable {ν : Type} {M : Lab ν} {W : M.Venue} {w : ν → ℂ}
 {t : Performance W.C (R.thread U)} {F : V.C.Obj ⥤ W.C.Obj}
 (h : Bay V s) (j : Bay W t) (hz : z ∈ L.tube) (hw : w ∈ M.tube)
local notation "P" => V.P.price z
local notation "Q" => W.P.price w

lemma Rings.propels (r : Rings s t Q F) :
    (h.sea hz).loom.Propels (j.sea hw).loom F := r

section
variable (r : Rings s t (W.P.price w) F)
  (ex : TriCat.Exact (C := V.C.triCat) (D := W.C.triCat) F)
  {c : ℝ} (cn : 0 ≤ c)
  (bd : ∀ X : V.C.Obj, (W.P.price w).mass (F.obj X) ≤ c * (V.P.price z).mass X)
include r ex cn bd h j hz hw

lemma Rings.sound {X} (x : Sound V s X) : Sound W t (F.obj X) := by
  obtain ⟨a, f⟩ := x hz
  refine j.sound hw ⟨c*a, fun d => ?_⟩
  rw [mul_assoc]
  exact ((r.propels h j hz hw).cost ex bd d X).trans (mul_le_mul_of_nonneg_left (f d) cn)
end

lemma passes
    (r : (h.sea hz).loom.Passes (j.sea hw).loom F)
    (G : h.veneer.C.Obj ⥤ j.veneer.C.Obj)
    (i : ∀ X, F.obj (h.skin.inc.obj X) ≅ j.skin.inc.obj (G.obj X)) :
    (h.loom hz).Passes (j.loom hw) G := by
  intro n
  obtain ⟨m, f⟩ := r n
  exact ⟨m, fun d X x => (j.tight hw _ _ _).mpr
    (tight_move (f ((h.tight hz _ _ _).mp x)) (i X))⟩

end OAI.NumberTheory.Langlands.Reservoir.River
end
end
