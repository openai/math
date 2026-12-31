module
import OAI.NumberTheory.Langlands.Price.RCost
import OAI.NumberTheory.Langlands.TriCat.TriAPI

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Run.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.EchoChain

/-!
# Underlying chain certificate for a sweep
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

open Probe CategoryTheory.Functor

section

variable {C : TriCat.{0}} {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}

lemma Echo.rcost (h : Echo f g) (P : Price C) (t : ℝ) :
    P.rcost t f = P.rcost t g := by
  obtain ⟨e,d,w⟩ := h
  rw [← P.rcost_comp_iso t f d.hom,w,P.rcost_iso_comp]

lemma Echo.cone (h : Echo f g) :
    Nonempty (C.coneObj f ≅ C.coneObj g) := by
  obtain ⟨e,d,w⟩ := h
  obtain ⟨a,t⟩ := C.coneObj_tri f
  obtain ⟨b,u⟩ := C.coneObj_tri g
  have v : C.tri g (d.inv ≫ a) := t.of_iso e d (.refl _) w (by simp)
  exact (v.cone_iso u).nonempty

end

variable {ι : Type} {d : ι → ℕ} {m : ℤ}
variable {A D : DGCat.{0}} [Stable A] [Stable D]
variable (r : Run ι m) (P : Price D.triCat) (Q : Price A.triCat)
  (Ω : D.Obj ⥤ (Probe.cat ℚ d A).Obj)

abbrev Run.eval (x : ι → ℚ) := Ω ⋙ Probe.eval ℚ d A x

/-- Upper-degree verification at test spots. -/
def RailSafe (n : ℕ) (q : ℤ) (X : D.Obj) : Prop :=
  ∀ x, r.center n ≤ x → x ≤ r.ceiling → Q.High (-q-1) ((Run.eval Ω x).obj X)

variable {K Y : ℕ ⥤ D.Obj}

structure Tram (k : K ⟶ Y) : Prop where
  high (n) : RailSafe r Q Ω n m (K.obj n)
  delta (n) : r.degree (n+1) ≤ m →
    RailSafe r Q Ω (n+1) (r.degree (n+1)) (D.triCat.coneObj (K.map (stride n)))
  solve {Z : ℕ ⥤ D.Obj} (i : Z ⟶ Y) :
    (∀ n, Leg P.toCuts (r.θ n) (i.app n)) →
    ∃ f : K ⋙ Ω ⟶ Z ⋙ Ω, f ≫ whiskerRight i Ω = whiskerRight k Ω ∧
      ∀ n, r.degree (n+1) ≤ m →
        Q.rcost (bell (r.degree (n+1)))
          ((Probe.eval ℚ d A (r.center (n+1))).map (f.app (n+1))) ≤ r.err n

variable {r P Q Ω}

omit [Stable D] in
lemma RailSafe.iso {n q X X'} (h : RailSafe r Q Ω n q X) (e : X ≅ X') : RailSafe r Q Ω n q X' :=
  fun x l u => Q.high_iso (h x l u) ((Run.eval Ω x).mapIso e)

lemma Tram.echo {K' Y' : ℕ ⥤ D.Obj} {k : K ⟶ Y} {k' : K' ⟶ Y'}
    (h : Tram r P Q Ω k) (e : Echo k k') : Tram r P Q Ω k' := by
  obtain ⟨a,b,w⟩ := e
  refine ⟨fun n => (h.high n).iso (a.app n),fun n l =>
    (h.delta n l).iso (Echo.via a _).cone.some, ?_⟩
  intro Z i j
  obtain ⟨f,v,m⟩ := h.solve (i ≫ b.inv)
    (fun n => (j n).echo ((Echo.post b.inv).app n).symm)
  refine ⟨whiskerRight a.inv Ω ≫ f,?_, fun n l =>
    le_of_eq_of_le ((((Echo.pre (whiskerRight a.inv Ω)).app _).map _).rcost _ _) (m n l)⟩
  rw [← cancel_mono (whiskerRight b.inv Ω), Category.assoc, Category.assoc,
    ← whiskerRight_comp, v, ← whiskerRight_comp, ← whiskerRight_comp]
  congr 1
  rw [← cancel_epi a.hom, ← Category.assoc, ← Category.assoc a.hom k', ← w]
  simp

variable [Fintype ι] {Q' : Price (Probe.cat ℚ d A).triCat}

-- Speeds defeq through nested categories.
set_option backward.isDefEq.lazyProjDelta false in
lemma Tram.loop {K Y : Diag seq D} {k : K ⟶ Y}
    (h : Tram r P Q Ω (beltMap k)) (s : Sound r P Q Q' Ω) (t : Track P r.θ Y) :
    Nonempty (Loop r P Q Ω t k) := by
  obtain ⟨f,e,w⟩ := h.solve (beltMap t.map) t.leg
  refine ⟨⟨f.app, fun n => (NatTrans.congr_app e n).symm, ?_,
    fun n x => h.high n x, w, ?_⟩⟩
  · intro n
    rw [← belt_stride, ← belt_stride]
    exact f.naturality _
  intro n l x a b
  rw [← belt_stride]
  obtain ⟨_,t⟩ := D.triCat.coneObj_tri ((belt K).map (stride n))
  let g := (Probe.eval ℚ d A x).map (Ω.map ((belt K).map (stride n)))
  obtain ⟨_,u⟩ := A.triCat.coneObj_tri g
  exact Q.high_iso (h.delta n l x a b) ((s.exact x (s.display.exact t)).cone_iso u).choose

lemma Echo.components {C : Type} [Category.{0} C] {X Y Z T : ℕ ⥤ C}
    {f : X ⟶ Y} {g : Z ⟶ T}
    (a : ∀ n, X.obj n ≅ Z.obj n) (b : ∀ n, Y.obj n ≅ T.obj n)
    (ea : ∀ n, X.map (stride n) ≫ (a _).hom = (a _).hom ≫ Z.map (stride n))
    (eb : ∀ n, Y.map (stride n) ≫ (b _).hom = (b _).hom ≫ T.map (stride n))
    (w : ∀ n, f.app n ≫ (b n).hom = (a n).hom ≫ g.app n) : Echo f g := by
  let α : X ⟶ Z := NatTrans.ofSequence (fun n => (a n).hom) ea
  let β : Y ⟶ T := NatTrans.ofSequence (fun n => (b n).hom) eb
  exact ⟨NatIso.ofComponents a (fun _ => α.naturality _), NatIso.ofComponents b (fun _ => β.naturality _),
    by ext n; exact w n⟩

omit [Stable D] in
lemma belt_post {R : DGCat.{0}} (F : Enh R D) {X Y : Diag seq R} (k : X ⟶ Y) :
    Echo (whiskerRight (beltMap k) F.h) (beltMap ((F.post seq).h.map k)) := by
  have e (Z : Diag seq R) (n) :
      (belt Z ⋙ F.h).map (stride n) ≫ 𝟙 _ =
        𝟙 _ ≫ (belt (F.comp Z)).map (stride n) := by
    rw [Category.comp_id,Category.id_comp,Functor.comp_map,belt_stride,belt_stride]
    exact (F.comp_step ..).symm
  refine Echo.components (fun _ => .refl _) (fun _ => .refl _) (e X) (e Y) (fun n => ?_)
  exact (Category.comp_id _).trans ((atV_post_enh ..).symm.trans (Category.id_comp _).symm)

omit [Stable D] in
lemma spoil_echo {Y : Diag seq D} (k : K ⟶ belt Y) :
    ∃ f : spoil K ⟶ Y, Echo k (beltMap f) := by
  obtain ⟨f,e⟩ := spoil_surj k
  refine ⟨f,Echo.components (fun _ => .refl _) (fun _ => .refl _) (fun n => ?_)
    (fun _ => by simp) (fun n =>
      (Category.comp_id _).trans ((e n).symm.trans (Category.id_comp _).symm))⟩
  exact (Category.comp_id _).trans (((belt_stride ..).trans (spoil_step ..)).symm.trans
    (Category.id_comp _).symm)

variable {R : DGCat.{0}} {j : Enh R D} {Y : Diag seq R} {K : ℕ ⥤ R.Obj}

lemma exit_tram {X : Diag seq D} (t : r.Ticket d P X)
    (dc : P.DirectComplete) (s : Sound r P Q Q' Ω)
    (x : P.StrongSeq X) (e : j.comp Y ≅ X)
    {k : K ⟶ belt (hop r.mono Y)}
    (h : Tram r P Q Ω (whiskerRight k j.h)) :
    ∃ g : hop r.last_strict.monotone (spoil K) ⟶ Y,
      Predict P r.p ((j.post seq).h.map g) := by
  obtain ⟨f,w⟩ := spoil_echo k
  have h' := h.echo ((w.whisker j.h).trans (belt_post j f))
  obtain ⟨a⟩ := track_exists P r.θ_anti.antitone (j.comp (hop r.mono Y))
  exact t.exit dc s x e (h'.loop s a).some

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
