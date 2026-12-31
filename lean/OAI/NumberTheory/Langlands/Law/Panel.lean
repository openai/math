module

public import OAI.NumberTheory.Langlands.LawBattery
public import OAI.NumberTheory.Langlands.MorMetric
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Panel comparison

Approximate isomorphism on finite arrows; also stable approximate
isomorphism up to batteries. The raw data are maps on objects and arrows
("panels"); no additivity/functoriality required until the final limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open Filter

structure Panel (C A : Ac) where
  obj : C → A
  map : ∀ {X Y}, Mor X Y → Mor (obj X) (obj Y)

namespace Panel

variable {C A B : Ac}

@[instance_reducible] def of (F : AF C A) : Panel C A := ⟨F,F.map⟩

@[instance_reducible] def post (P : Panel C A) (H : AF A B) : Panel C B :=
  ⟨_,fun f => H.map (P.map f)⟩

abbrev amp [Tensor A] (P : Panel C A) (W : A) : Panel C A := P.post (tRight W)

/-- Reflection of functoriality. -/
theorem lift {P : Panel C A} {H : AF A B} (h : H.Faithful)
    (G : AF C B) (e : ∀ X, IsoA (H (P.obj X)) (G X))
    (v : ∀ {X Y} (f : Mor X Y),
      H.map (P.map f) ≫ₐ (e Y).hom = (e X).hom ≫ₐ G.map f) :
    ∃ F : AF C A, of F = P ∧ Nonempty (AI (F.seq H) G) := by
  refine ⟨⟨_,P.map,?_,?_,?_⟩,rfl,⟨⟨e,v⟩⟩⟩
  · intro X
    apply h
    apply (e X).hom_isIso.cancel_right.mp
    rw [v, H.map_aid,G.map_aid,Mor.seq_aid,Mor.aid_seq]
  · intro X Y Z f g
    apply h
    apply (e Z).hom_isIso.cancel_right.mp
    rw [v, H.map_seq,G.map_seq,Mor.seq_assoc,v,← Mor.seq_assoc
      (H.map (P.map f)),v,Mor.seq_assoc]
  · intro X Y f g
    apply h
    apply (e Y).hom_isIso.cancel_right.mp
    rw [v, H.map_add,G.map_add,Mor.add_seq,Mor.seq_add,v,v]

abbrev Arr (C : Ac) := Σ X Y : C, Mor X Y

variable [Abel A] [Measured A]

def Close (P Q : Panel C A) (s : Finset (Arr C)) (ε : ℝ) : Prop :=
  ∃ e : ∀ X, IsoA (P.obj X) (Q.obj X), ∀ {X Y} (f : Mor X Y), (⟨_,_,f⟩ : Arr C) ∈ s →
    dist (P.map f ≫ₐ (e Y).hom) ((e X).hom ≫ₐ Q.map f) ≤ ε

variable {P Q R : Panel C A} {s t : Finset (Arr C)} {ε δ : ℝ}

namespace Close

open CategoryTheory.Langlands

theorem mono (h : Close P Q s ε) (ht : t ⊆ s) (d : ε ≤ δ) : Close P Q t δ :=
  h.imp fun _ v _ _ f hf => (v f (ht hf)).trans d

theorem iso (e : ∀ X, IsoA (P.obj X) (Q.obj X))
    (v : ∀ {X Y} (f : Mor X Y), P.map f ≫ₐ (e Y).hom = (e X).hom ≫ₐ Q.map f) :
    Close P Q s 0 :=
  ⟨e, fun f _ => by rw [v,dist_self]⟩

theorem symm (h : Close P Q s ε) : Close Q P s ε := by
  obtain ⟨e,v⟩ := h
  refine ⟨fun X => (e X).symm,fun {X Y} f hf => ?_⟩
  have k := (Mor.dist_seq_left _ _ (e Y).inv).trans (v f hf)
  rw [Mor.seq_assoc,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid] at k
  have k := (Mor.dist_seq_right (e X).inv _ _).trans k
  rw [IsoA.inv_hom_seq,dist_comm] at k
  exact k

theorem trans (h : Close P Q s ε) (k : Close Q R s δ) : Close P R s (ε+δ) := by
  obtain ⟨e,u⟩ := h
  obtain ⟨d,v⟩ := k
  refine ⟨fun X => (e X).trans (d X),fun {X Y} f hf => ?_⟩
  rw [IsoA.trans_hom,IsoA.trans_hom,← Mor.seq_assoc (P.map f),Mor.seq_assoc (e X).hom]
  apply (dist_triangle _ _ _).trans
  apply add_le_add ((Mor.dist_seq_left _ _ (d Y).hom).trans (u f hf))
  rw [Mor.seq_assoc]
  exact (Mor.dist_seq_right _ _ _).trans (v f hf)

variable [Tensor A] {W V : A}

theorem change_amp (e : IsoA W V) :
    Close (P.amp W) (P.amp V) s 0 :=
  iso (fun X => (tLeft (P.obj X)).iso e) fun _ => (wr_seq_wl ..).trans (wl_seq_wr ..).symm

theorem assoc :
    Close ((P.amp W).amp V) (P.amp (W ⊗ₒ V)) s 0 := by
  refine iso (fun X => tAssoc (P.obj X) W V) (fun f => ?_)
  have h := tAssoc_nat (P.map f) (aid W) (aid V)
  rw [tMap_aid] at h
  exact h

theorem merge (h : Close ((P.amp W).amp V) ((Q.amp W).amp V) s ε) :
    Close (P.amp (W ⊗ₒ V)) (Q.amp (W ⊗ₒ V)) s ε := by
  simpa only [zero_add, add_zero] using assoc.symm.trans (h.trans assoc)

variable [TensorMeasured A]

theorem amplify (h : Close P Q s ε) (w : len A W = 1) : Close (P.amp W) (Q.amp W) s ε := by
  obtain ⟨e,u⟩ := h
  refine ⟨fun X => (tRight W).iso (e X), fun {X Y} f hf => ?_⟩
  change dist ((tRight W).map (P.map f) ≫ₐ (tRight W).map (e Y).hom)
    ((tRight W).map (e X).hom ≫ₐ (tRight W).map (Q.map f)) ≤ _
  rw [← AF.map_seq,← AF.map_seq,Mor.dist_eq, ← AF.map_sub, (tRight_scales W).rk_mul,w,one_mul]
  exact u f hf

end Close

variable [Tensor A]

/-- Stable closeness. -/
def Near (P Q : Panel C A) (s : Finset (Arr C)) (ε : ℝ) : Prop :=
  ∀ᶠ W in batteryFilter (len A), Close (P.amp W) (Q.amp W) s ε

theorem Near.mono (h : Near P Q s ε) (ht : t ⊆ s) (d : ε ≤ δ) : Near P Q t δ :=
  Eventually.mono h fun _ b => b.mono ht d

theorem Near.trans (h : Near P Q s ε) (k : Near Q R s δ) : Near P R s (ε+δ) :=
  (Eventually.and h k).mono fun _ b => b.1.trans b.2

variable [TensorMeasured A] {W : A}

theorem Near.exists_battery (h : Near P Q s ε) :
    ∃ W, len A W = 1 ∧ Close (P.amp W) (Q.amp W) s ε :=
  have := batteryFilter.len_neBot A
  ((batteryFilter.mass _).and h).exists

theorem Near.battery (rich : BatteryRich A) (w : len A W = 1) :
    Near (P.amp W) P s 0 := by
  unfold Near
  filter_upwards [rich.eventually_iso (w.trans (len_tUnit A).symm)]
  rintro V ⟨e⟩
  exact (Close.assoc.trans (Close.change_amp (e.trans (tLUnit V)))).mono
    Finset.Subset.rfl (by rw [zero_add])

theorem Close.near (h : Close P Q s ε) : Near P Q s ε :=
  (batteryFilter.mass _).mono fun _ w => h.amplify w

theorem Close.of_battery (rich : BatteryRich A) (w : len A W = 1)
    (h : Close (P.amp W) (Q.amp W) s ε) : Near P Q s ε := by
  have b : Near P (P.amp W) s 0 :=
    Eventually.mono (Near.battery rich w) (fun _ e => e.symm)
  simpa only [add_zero, zero_add] using b.trans (h.near.trans (Near.battery rich w))

end Panel
end OAI.NumberTheory.Langlands.Law

