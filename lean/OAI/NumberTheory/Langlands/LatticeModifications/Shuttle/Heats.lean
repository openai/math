module
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.RCost
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.DG.Exact

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Boiler

/-!
# Consuming attachment certificates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

open Probe Pane CategoryTheory.Functor

variable {ι : Type} {d : ι → ℕ} {m : ℤ}
variable {A B D R M V : DGCat.{0}}
variable [Stable A] [Stable B] [Stable D] [Stable R] [Stable M] [Stable V]
variable {r : Run ι m} {P : Price D.triCat} {Q : Price A.triCat}
variable {W : Price (Probe.cat ℚ d A).triCat}
variable {Ω : D.Obj ⥤ (Probe.cat ℚ d A).Obj} {J : Enh A B}
variable {S : R.Obj ⥤ D.Obj}
variable {F : Enh R M} {G : M.Obj ⥤ (SubLine.cat d r.patch B).Obj}
variable {p : Pantry R.triCat} {a : Theater r.patch P W J V}

omit [Stable D] in
lemma RailSafe.mono {i n : ℕ} {q b : ℤ} {X} (h : RailSafe r Q Ω i q X)
    (w : i ≤ n) (l : q ≤ b) : RailSafe r Q Ω n b X :=
  fun x a u => Q.high_mono (h x ((r.center_mono w).trans a) u) (by gcongr)

namespace Pantry

private lemma pay (ex : TriCat.Exact (C := M.triCat)
    (D := (SubLine.cat d r.patch B).triCat) G)
    {n E} (h : fee r Q J G n E)
    {U V : A.Obj} (f : U ⟶ V) {H K : M.Obj} (x : H ⟶ K)
    {u : K ⟶ E} (t : M.triCat.tri x u)
    (e : Echo (J.h.map f) ((vert B (r.spot d (n+1))).h.map (G.map x)))
    (w : r.Hot n) : Q.rcost (bell (r.degree (n+1))) f ≤ r.err n := by
  have b := (vert B (r.spot d (n+1))).exact (ex t)
  obtain ⟨_,a⟩ := A.triCat.coneObj_tri f
  obtain ⟨_,aa⟩ := B.triCat.coneObj_tri (J.h.map f)
  obtain ⟨_,bb⟩ := B.triCat.coneObj_tri ((vert B (r.spot d (n+1))).h.map (G.map x))
  exact h w _ ⟨((J.exact a).cone_iso aa).choose ≪≫ e.cone.some ≪≫ (bb.cone_iso b).choose⟩

variable [Fintype ι]
variable (sound : Sound r P Q W Ω) (s : TriCat.Exact (C := R.triCat) (D := D.triCat) S)
variable (fit : p.Fit r Q Ω S)

include sound s

open Limits in
private lemma safe_batch {n q} {c : R.Obj → Prop}
    (g : ∀ X, c X → RailSafe r Q Ω n q (S.obj X)) {X}
    (h : Batch (C := R.triCat) c X) :
    RailSafe r Q Ω n q (S.obj X) := by
  intro x l u
  have e := s.comp (sound.display.exact.comp (sound.exact x))
  induction h with
  | zero => exact Q.high_zero _ (e.isZero (isZero_zero _))
  | item f => exact g _ f x l u
  | mid t _ _ a b => exact Q.high_ext (t.map e) a b

include fit

private lemma safe_storage {n X} (k : p.stored n X) :
    RailSafe r Q Ω n m (S.obj X) :=
  safe_batch sound s (by rintro Y ⟨i,l,y⟩; exact (fit i _ y).mono l (min_le_left ..)) k

private lemma safe_delta {K : ℕ ⥤ R.Obj} (e : p.Eats K) (n : ℕ) :
    RailSafe r Q Ω (n+1) (r.degree (n+1))
      (D.triCat.coneObj ((K ⋙ S).map (stride n))) := by
  obtain ⟨G,_,t,p⟩ := (e n).2
  obtain ⟨_,a⟩ := D.triCat.coneObj_tri ((K ⋙ S).map (stride n))
  exact (safe_batch sound s (fun _ g => (fit n _ g).mono le_rfl (min_le_right ..)) p).iso
    ((s t).cone_iso a).choose

lemma heat [StrictifyLaw] {Y : ℕ ⥤ R.Obj}
    (ff : (view d r.patch J).FullyFaithful)
    (sun : SunLaw d r.patch J)
    (ex : TriCat.Exact (C := M.triCat) (D := (SubLine.cat d r.patch B).triCat) G)
    (fresh : p.Fresh F) (toY : p.FreshTo F Y)
    (refund : p.Refund r Ω J S F G Y)
    (heater : p.Heater S F G Q a Y) :
    ∃ (K : ℕ ⥤ R.Obj) (k : K ⟶ Y), p.Eats K ∧ Tram r P Q Ω (whiskerRight k S) := by
  obtain ⟨H,u,o,att⟩ := heater
  obtain ⟨K,k,x,e,w,t⟩ := brew u fresh toY att
  refine ⟨K,k,e,fun n => safe_storage sound s fit (e n).1,
    fun n _ => safe_delta sound s fit e n, ?_⟩
  intro Z i legs
  obtain ⟨_,β,b,v⟩ := refund k e
  obtain ⟨f,l,g⟩ := a.compare r.timing legs sound.display ff sun b o
    ((Chord.comp (whiskerRight x G) (whiskerRight u G)).echo (.refl _) (.refl _)
      (by rw [← whiskerRight_comp,w]; exact v))
  refine ⟨f,l,fun n a => ?_⟩
  obtain ⟨_,_,m,h⟩ := t n
  exact pay ex h _ _ m (g (n+1)) a

end Pantry

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
