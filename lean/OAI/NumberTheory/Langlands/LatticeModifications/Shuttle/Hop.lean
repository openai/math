module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Predict
public import OAI.NumberTheory.Langlands.DG.SeqPost
import OAI.NumberTheory.Langlands.Price.SRCCut

/-!
# Applying predictions at the final step of each block
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG

section

variable {D : DGCat.{0}} {k : ℕ → ℕ} (m : Monotone k)

/-- Use only the given indices, nonfunctorially. -/
abbrev hop (X : Diag seq D) : Diag seq D :=
  seq.mk (fun n => X.ob (k n)) (fun _ => X.go (m (Nat.le_succ _)))

lemma hop_step (X : Diag seq D) (n : ℕ) :
    (hop m X).step n = X.go (m (Nat.le_succ n)) := seq.mk_step ..

lemma hop_go (X : Diag seq D) {i j : ℕ} (h : i ≤ j) :
    (hop m X).go h = X.go (m h) := by
  induction h with
  | refl => rw [DGCat.Obj.go_id, DGCat.Obj.go_id]
  | @step j h ih => rw [← DGCat.Obj.go_step _ h, ih, hop_step, DGCat.Obj.go_go]

lemma hop_can_map {X Y : Diag seq D} (f : X ⟶ Y) :
    ∃ g : hop m X ⟶ hop m Y, ∀ n, atV g n = atV f (k n) :=
  seq.full _ _ _ (fun _ => by rw [hop_step, hop_step]; exact seq.go_naturality f _)

def hopMap {X Y : Diag seq D} (f : X ⟶ Y) : hop m X ⟶ hop m Y :=
  (hop_can_map m f).choose

lemma hopMap_atV {X Y : Diag seq D} (f : X ⟶ Y) (n) :
    atV (hopMap m f) n = atV f (k n) := (hop_can_map m f).choose_spec n

lemma hop_cancel (X : Diag seq D) {l : ℕ → ℕ} (t : Monotone l) (h : ∀ n, l (k n) = n) :
    Nonempty (hop m (hop t X) ≅ X) := by
  suffices hx : ∀ (q : ℕ → ℕ) (t : Monotone q), q = id → Nonempty (hop t X ≅ X) by
    obtain ⟨e,_⟩ := seq.full_iso (hop m (hop t X)) (hop (t.comp m) X)
      (fun n => Iso.refl (X.ob (l (k n)))) (fun n => by
        erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id,
          hop_step, hop_step, hop_go])
    exact ⟨e ≪≫ (hx _ _ (funext h)).some⟩
  rintro _ hm rfl
  exact (seq.full_iso (hop hm X) X (fun _ => Iso.refl _) (fun n => by
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, hop_step]
    exact X.go_succ n)).nonempty

lemma hop_comp {C : DGCat.{0}} (j : Enh C D) (X : Diag seq C) :
    ∃ e : hop m (j.comp X) ≅ j.comp (hop m X), ∀ n, atV e.hom n = 𝟙 _ :=
  seq.full_iso (hop m (j.comp X)) (j.comp (hop m X)) (fun _ => Iso.refl _) fun n => by
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, hop_step,
      DGCat.Obj.comp_step, hop_step, DGCat.Obj.comp_go]

end

open Filter Topology

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat}
variable {Y A K : Diag seq D} {p : ℝ} {k : ℕ → ℕ}

/-- Truncation inclusion. -/
structure Leg {C : TriCat.{0}} (P : Cuts C) (p : ℝ) {X Y : C} (j : X ⟶ Y) : Prop where
  high : P.High p X
  low ⦃Z : C⦄ {u : Y ⟶ Z} (t : C.tri j u) : P.Low p Z

structure Track (P : Price D.triCat) (θ : ℕ → ℝ) (Y : Diag seq D) where
  A : Diag seq D
  map : A ⟶ Y
  leg (n : ℕ) : Leg P.toCuts (θ n) (atV map n)

variable {θ : ℕ → ℝ} (t : Track P θ Y)

lemma track_exists (P : Price D.triCat) (h : Antitone θ) (Y : Diag seq D) :
    Nonempty (Track P θ Y) := by
  obtain ⟨A,_,⟨a,_,tr⟩,p⟩ := P.cut_sequence h Y
  exact ⟨A,a,fun n => ⟨(p n).1,fun _ _ s =>
    P.low_iso (p n).2 (((tr.vertex n).cone_iso s).choose)⟩⟩

theorem Track.predict {C : TriCat.{0}} {Q : Price C} {F : D.triCat ⥤ C}
    (d : P.Display Q F) (dc : P.DirectComplete)
    (m : Monotone k) (ht : Tendsto (θ ∘ k) atTop (𝓝 p)) (hp : ∀ n, p ≤ θ (k n))
    (hy : P.StrongSeq (hop m Y)) {f : K ⟶ Y}
    (κ : ∀ n : ℕ, F.obj (K.ob n) ⟶ F.obj (t.A.ob n))
    (step : ∀ n : ℕ, F.map (K.step n) ≫ κ (n+1) = κ n ≫ F.map (t.A.step n))
    (err : ∀ q, Tendsto (fun n => Q.rcost q (κ (k n))) atTop (𝓝 0))
    (eq : ∀ n : ℕ, F.map (atV f n) = κ n ≫ F.map (atV t.map n)) :
    Predict P p (hopMap m f) := by
  have nat {i j} (h : i ≤ j) : F.map (K.go h) ≫ κ j = κ i ≫ F.map (t.A.go h) := by
    induction h with
    | refl => simp
    | @step j h ih =>
      rw [← K.go_step h, ← t.A.go_step h, F.map_comp, F.map_comp, Category.assoc, step,
        ← Category.assoc, ih, Category.assoc]
  obtain ⟨_,_,tr⟩ := (seq ⤇ D).triCat.cone (hopMap m t.map)
  refine Predict.approx d (A := hop m t.A) (fun i => κ (k i)) ?_ err ?_
    (Shuttle.predict dc hy ht hp tr ?_)
  · intros; rw [hop_go, hop_go]; exact nat _
  · intro n; rw [hopMap_atV, hopMap_atV, eq]
  · intro n
    have v := tr.vertex n
    rw [hopMap_atV] at v
    exact ⟨(t.leg _).high,(t.leg _).low v⟩

lemma Predict.exit (dc : P.DirectComplete)
    {C : DGCat.{0}} (j : Enh C D) (m : Monotone k) {X Y : Diag seq C} {f : X ⟶ Y}
    (h : Predict P p (hopMap m ((j.post seq).h.map f))) :
    Predict P p ((j.post seq).h.map (hopMap m f)) := by
  obtain ⟨i,u⟩ := hop_comp m j X
  obtain ⟨e,v⟩ := hop_comp m j Y
  refine h.iso dc i e fun n => ?_
  erw [u, v, Category.comp_id, Category.id_comp]
  refine (hopMap_atV ..).trans ((atV_post_enh ..).trans
    ((congrArg _ (hopMap_atV ..)).symm.trans (atV_post_enh ..).symm))

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
