module

public import OAI.NumberTheory.Langlands.WD.Split
public import OAI.NumberTheory.Langlands.WD.ClebschGordan
public import OAI.NumberTheory.Langlands.WD.EndClass
public import OAI.NumberTheory.Langlands.FssMore
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Operations on split pairs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  {A B : WD k W}

namespace Split

theorem prod (ha : A.Split) (hb : B.Split) : (A.prod B).Split :=
  split_prod_iff.mpr ⟨ha,hb⟩

theorem pi {ι : Type} [Finite ι] {X : ι → WD k W} (h : ∀ i, (X i).Split) :
    (WD.pi X).Split :=
  (split_pi_iff X).mpr h

/-- Reduce to strings by isomorphisms and finite sums. -/
theorem reduce (h : A.Split) (P : WD k W → Prop)
    (iso : ∀ {X Y : WD k W}, X.Iso Y → P Y → P X)
    (sum : ∀ {ι : Type} [Finite ι] (X : ι → WD k W), (∀ i, P (X i)) → P (WD.pi X))
    (basis : ∀ X hx m, P (string X hx m)) :
    P A :=
  iso h (sum _ (fun _ => basis ..))

theorem dual (h : A.Split) : A.dual.Split := by
  refine h.reduce (fun X => X.dual.Split)
    (fun e => e.dual.split_iff.mpr) (fun X h => ?_) (fun X hx m => ?_)
  · exact (dual_pi X).split_iff.mpr (.pi h)
  · exact (dual_string X hx m).split_iff.mpr (split_string ..)

/-- To check a sum-stable property on tensor products of split pairs,
one may reduce to strings on both sides. -/
private theorem reduce_tensor (ha : A.Split) (hb : B.Split) (P : WD k W → Prop)
    (iso : ∀ {X Y : WD k W}, X.Iso Y → P Y → P X)
    (sum : ∀ {ι : Type} [Finite ι] (X : ι → WD k W), (∀ i, P (X i)) → P (WD.pi X))
    (basis : ∀ X hx m Y hy n, P ((string X hx m).tensor (string Y hy n))) :
    P (A.tensor B) := by
  refine ha.reduce (fun X => P (X.tensor B))
    (fun e => iso (e.tensor (.refl _)))
    (fun _ h => iso (pi_tensor ..) (sum _ h))
    fun X hx m => ?_
  exact hb.reduce (fun Y => P ((string X hx m).tensor Y))
    (fun e => iso ((Iso.refl _).tensor e))
    (fun _ h => iso (tensor_pi ..) (sum _ h)) (basis X hx m)

theorem tensor (ha : A.Split) (hb : B.Split) : (A.tensor B).Split := by
  apply ha.reduce_tensor hb Split (fun e => e.split_iff.mpr) (fun _ => pi)
  intro X hx m Y hy n
  exact (tensor_string_string X Y hx hy m n).split_iff.mpr (.pi fun _ => split_string ..)

theorem linHom (ha : A.Split) (hb : B.Split) : (A.linHom B).Split :=
  (dual_tensor_hom ..).split_iff.mp (ha.dual.tensor hb)

theorem twistChar (h : A.Split) (χ : W →* k) (hχ : IsOpen (χ.ker : Set W)) :
    (A.twistChar χ hχ).Split :=
  (tensor_line ..).split_iff.mp (h.tensor (split_of_N_eq_zero rfl))

theorem comp (h : A.Split) {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
    (f : W' →* W) (hf : Compatible f) : (A.comp f hf).Split := by
  refine h.reduce (fun X => (X.comp f hf).Split)
    (fun e => (e.comp f hf).split_iff.mpr)
    (fun X h => ?_) (fun X hx m => ?_)
  · rw [comp_pi]; exact pi h
  · rw [comp_string]; exact split_string ..

end Split

theorem split_dual_iff : A.dual.Split ↔ A.Split :=
  ⟨fun h => (dual_dual A).split_iff.mp h.dual, Split.dual⟩

theorem split_twistChar_iff (χ : W →* k) (hχ : IsOpen (χ.ker : Set W)) :
    (A.twistChar χ hχ).Split ↔ A.Split :=
  ⟨fun h => by simpa using h.twistChar _ (isOpen_ker_invChar _ hχ), fun h => h.twistChar ..⟩

theorem split_unram_iff (a : kˣ) : (A.unram a).Split ↔ A.Split :=
  split_twistChar_iff ..

theorem split_tate_iff (b : ℤ) : (A.tate b).Split ↔ A.Split :=
  split_unram_iff ..


theorem Fss.split (h : A.Fss) : A.Split :=
  split_iff.mpr fun m =>
    (h.semisimple.sub _).exists_rightInverse _ (A.mkTop_surjective m)

theorem split_fss (A : WD k W) : A.fss.Split := (A.fss_fss).split

theorem fss_iff_split :
    A.Fss ↔ A.Split ∧ ∀ m, (A.top m).Semisimple := by
  refine ⟨fun h => ⟨h.split, h.top⟩, fun ⟨e, h⟩ => ?_⟩
  unfold Split model at e
  rw [e.fss_iff, fss_pi_iff]
  exact fun i => (fss_string_iff ..).mpr (h i)

theorem Split.fss_iff_coinv (h : A.Split) : A.Fss ↔ A.coinv.Semisimple :=
  ⟨Fss.coinv, fun hc => fss_iff_split.mpr ⟨h, fun _ => (hc.sub _).quot _⟩⟩

theorem iso_fss_iff_top :
    A.fss.Iso B.fss ↔ ∀ m, ((A.top m).fss (A.openKer_top m)).Iso
      ((B.top m).fss (B.openKer_top m)) := by
  rw [(split_fss A).iso_iff_top (split_fss B)]
  simp_rw [top_fss]

theorem iso_fss_iff_gr :
    A.fss.Iso B.fss ↔ ∀ j, ((A.gr j).fss (A.openKer_gr j)).Iso
      ((B.gr j).fss (B.openKer_gr j)) := by
  rw [(split_fss A).iso_iff_gr (split_fss B)]
  simp_rw [gr_fss]


namespace Split

variable (h : A.Split) {b : ℕ} (hb : A.N ^ b = 0)
include h hb

theorem r_iso : A.r.Iso (FRep.pi fun m : Fin b =>
    FRep.pi fun i : Fin (m.val+1) => (A.top m).tateWeil i.val) :=
  (h.iso_model hb).r

theorem coinv_iso : A.coinv.Iso (FRep.pi fun m : Fin b => A.top m) :=
  (h.iso_model hb).coinv.trans ((coinv_pi _).trans (.pi fun _ => coinv_string ..))

theorem ker_iso : A.ker.Iso (FRep.pi fun m : Fin b => (A.top m).tateWeil m.val) :=
  (h.iso_model hb).ker.trans ((ker_pi _).trans (.pi fun _ => ker_string ..))

end Split

/-- Collect a sum over strings by grades. -/
theorem sum_positions {M : Type*} [AddCommMonoid M] (f : ℕ → ℤ → M) (b : ℕ) :
    ∑ m : Fin b, ∑ i : Fin (m.val+1), f m i.val =
      ∑ j ∈ Finset.Ioo (-(b:ℤ)) b, ∑ m ∈ gradeLengths b j, f m ((m-j)/2) := by
  unfold gradeLengths
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (m.val:ℤ) - 2*i.val)
    (fun i _ => Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr (by omega), hasGrade_iff.mpr ⟨i, rfl⟩⟩)
    (fun i _ j _ h => Fin.ext (by omega)) ?_ (fun i _ => congrArg (f m) (by omega))
  intro j hj
  obtain ⟨i, rfl⟩ := hasGrade_iff.mp (Finset.mem_filter.mp hj).2
  exact ⟨i, Finset.mem_univ _, rfl⟩

theorem Split.r_iso_gr (h : A.Split) {b : ℕ} (hb : A.N ^ b = 0) :
    A.r.Iso (FRep.pi fun j : Finset.Ioo (-(b:ℤ)) b => A.gr j) := by
  rw [← FRep.cl_eq_iff, (h.r_iso hb).cl]
  simp only [FRep.cl_pi]
  refine Eq.trans ?_ (Finset.sum_attach _ (fun j => (A.gr j).cl)).symm
  simp_rw [A.gr_sum hb]
  exact sum_positions (fun m i => ((A.top m).tateWeil i).cl) b

end OAI.NumberTheory.Langlands.WD
