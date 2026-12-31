module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope.Dust.Correct
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dock
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Stroke
import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns

/-! Adapting a local step -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope

open Exchange _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} {F : FieldOver G} {X Y Z : Slip F.K}

variable {n : ℕ} {E : Type}

abbrev Lattice (n : ℕ) (E : Type) (X : Slip F.K) := Coset n E (Q X).WB (Q X).MF

abbrev pull (f : X →ₐ[F.K] Y) : Lattice n E X → Lattice n E Y :=
  Coset.map (res f).wb (res f).mf (res f).mf_algebraMap

lemma pull_comp (f : X →ₐ[F.K] Y) (g : Y →ₐ[F.K] Z) (L : Lattice n E X) :
    pull (g.comp f) L = pull g (pull f L) := by
  obtain ⟨_,rfl⟩ := Coset.mk_surjective L
  simp only [pull,Coset.map_mk,res_comp,Osc.Hom.mf_comp,Gauge.map_comp_apply]

lemma pull_id (L : Lattice n E X) : pull (.id _ _) L = L := by
  obtain ⟨_,rfl⟩ := Coset.mk_surjective L
  rw [pull,Coset.map_mk,res_id,Osc.Hom.mf_id]
  rfl

def Match (s : Step n E) (t : Tag G.p F.K) (L M : Lattice n E X) : Prop :=
  ∃ x y, Coset.toMer x = L ∧ Coset.toMer y = M ∧ s.Modifies ((Q X).tag t).z x y

lemma match_mk {s : Step n E} {t : Tag G.p F.K} {L M : Lattice n E X} :
    Match s t L M ↔
      ∃ x : Gauge n E (Q X).Frame, Coset.mk _ (Gauge.map MF.of x) = L ∧
        Coset.mk _ (Gauge.map MF.of x * s.diag ((Q X).tag t).merZ) = M := by
  constructor
  · rintro ⟨_,_,rfl,rfl,x,rfl,rfl⟩
    exact ⟨x,rfl,by rw [Coset.toMer_mk,map_mul,s.map_diag,Tag.of_z]⟩
  · rintro ⟨x,rfl,rfl⟩
    refine ⟨_,_,rfl,?_,x,rfl,rfl⟩
    rw [Coset.toMer_mk,map_mul,s.map_diag,Tag.of_z]

variable {s : Step n E} {t : Tag G.p F.K} {L M : Lattice n E X}

private lemma mf_frame (f : X →ₐ[F.K] Y) (x : Gauge n E (Q X).Frame) :
    Gauge.map (res f).mf (Gauge.map MF.of x) =
      Gauge.map MF.of (Gauge.map (res f).frame x) := by
  ext
  exact (res f).mf_of _

lemma Match.map (h : Match s t L M) (f : X →ₐ[F.K] Y) :
    Match s t (pull f L) (pull f M) := by
  obtain ⟨x,rfl,rfl⟩ := match_mk.mp h
  simp only [pull,Coset.map_mk,map_mul,mf_frame,s.map_diag,Osc.Hom.mf_tag]
  exact match_mk.mpr ⟨_,rfl,rfl⟩

lemma step_pull (h : s.Modifies ((Q X).tag t).merZ L M) (f : X →ₐ[F.K] Y) :
    s.Modifies ((Q Y).tag t).merZ (pull f L) (pull f M) := by
  obtain ⟨x,rfl,rfl⟩ := h
  simp only [pull,Coset.map_mk,map_mul,s.map_diag,Osc.Hom.mf_tag]
  exact ⟨_,rfl,rfl⟩

lemma has_pull (h : Coset.HasMatch L) (f : X →ₐ[F.K] Y) : Coset.HasMatch (pull f L) := by
  obtain ⟨L,rfl⟩ := h
  obtain ⟨x,rfl⟩ := Coset.mk_surjective L
  rw [Coset.toMer_mk,pull,Coset.map_mk,mf_frame]
  exact ⟨Coset.mk _ _,rfl⟩

lemma adapter (h : s.Modifies ((Q X).tag t).merZ L M) (hl : Coset.HasMatch L) :
    X.Locally fun _ f => Match s t (pull f L) (pull f M) := by
  obtain ⟨L,rfl⟩ := hl
  obtain ⟨x,rfl⟩ := Coset.mk_surjective L
  rw [Coset.toMer_mk] at h ⊢
  obtain ⟨b,rfl⟩ := (s.modifies_mk ..).mp h
  obtain ⟨d,rfl⟩ := Dust.of_tag t
  refine (d.merPivot (b s.factor) (s.High s.factor)).mono ?_
  rintro Y f ⟨C,hC⟩
  let u : Gauge n E (Q Y).W := fun _ => C
  let g := algebraMap (Q Y).WB (Q Y).MF
  have hb : Gauge.map (res f).mf (Gauge.map (algebraMap _ _) b) =
      Gauge.map g (Gauge.map (res f).wb b) := by
    ext; exact (res f).mf_algebraMap _
  simp only [pull,Coset.map_mk,map_mul,mf_frame,hb,s.map_diag,Osc.Hom.mf_tag]
  obtain ⟨e,he⟩ : ∃ e : s.Edge ((Q Y).tag d.t).mer, e.src =
      Gauge.map WB.of u * Gauge.map (res f).wb b := by
    rw [Step.Edge.exists_src_iff]
    exact fun i => hC _ i.1.2 _ i.2.2
  have hu : Gauge.map MF.of (Gauge.map (algebraMap _ _) u⁻¹) =
      Gauge.map g (Gauge.map WB.of u⁻¹) := by
    ext; exact MF.of_algebraMap _
  refine match_mk.mpr ⟨Gauge.map (res f).frame x * Gauge.map (algebraMap _ _) u⁻¹,
    ?_,?_⟩
  · rw [map_mul,hu]
    exact ((Coset.mk_eq_mk ..).mpr ⟨_,rfl⟩).symm
  · rw [map_mul,hu,← s.mk_mul_edge (by rfl) e,he,mul_assoc (Gauge.map MF.of _),
      ← map_mul,map_inv,inv_mul_cancel_left]

def Touchable (L : Lattice n E X) : Prop :=
  ∀ (Y : Slip F.K) (f : X →ₐ[F.K] Y), Y.Locally fun _ g => Coset.HasMatch (pull (g.comp f) L)

lemma touch_step (h : s.Modifies ((Q X).tag t).merZ L M) (hl : Touchable L)
    (f : X →ₐ[F.K] Y) :
    Y.Locally fun _ g => Match s t (pull (g.comp f) L) (pull (g.comp f) M) := by
  refine (hl _ f).bind fun Z g hg => (adapter (step_pull h _) hg).mono fun _ k hk => ?_
  rw [AlgHom.comp_assoc,pull_comp,pull_comp _ k M]
  exact hk

lemma Touchable.step (hl : Touchable L) (h : s.Modifies ((Q X).tag t).merZ L M) :
    Touchable M :=
  fun _ f => (touch_step h hl f).mono fun _ _ ⟨_,_,_,e,_⟩ => ⟨_,e⟩

lemma touch_of_has (h : Coset.HasMatch L) : Touchable L := fun _ _ => .self (has_pull h _)

lemma touch_start (d : Dock n E (Q X)) : Touchable d.start := by
  suffices ∀ i, Touchable (Coset.mk (Q X).WB (d.tail i)) from this 0
  intro i
  induction i using Fin.reverseInduction with
  | last => exact touch_of_has (Coset.hasMatch_of_pole d.last)
  | cast i ih =>
    have h : (d.step i).Modifies ((Q X).tag (d.tag i)).merZ
        (Coset.mk (Q X).WB (d.tail i.castSucc)) (Coset.mk (Q X).WB (d.tail i.succ)) :=
      ⟨_,rfl,(d.lat i).symm⟩
    exact ih.step h.rev
