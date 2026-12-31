module

public import OAI.NumberTheory.Langlands.WD.SplitOps
public import OAI.NumberTheory.Langlands.FRep.RootsClass
public import OAI.NumberTheory.Langlands.FRep.Order

/-!
# Spectral decompositions

Characters and eigenvalue multisets in terms of grades and primitive
quotients. Consequence of splitting after Frobenius semisimplification.

-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (D E : WD k W) {b : ℕ} (hb : D.N ^ b = 0)


include hb in
theorem iso_fss_model : D.fss.Iso (D.model b).fss :=
  iso_fss_iff_top.mpr fun m => (D.top_model hb m).symm.fss _ _

namespace Iso

variable {D E}

theorem char_of_fss (h : D.fss.Iso E.fss) : D.r.char = E.r.char := by
  simpa only [char_fss] using h.r.char

theorem char_ker_of_fss (h : D.fss.Iso E.fss) :
    (D.ker).char = (E.ker).char := by
  simpa only [ker_fss, FRep.char_fss] using (h.ker).char

theorem char_coinv_of_fss (h : D.fss.Iso E.fss) :
    (D.coinv).char = (E.coinv).char := by
  simpa only [coinv_fss, FRep.char_fss] using (h.coinv).char

theorem char_gr_of_fss (h : D.fss.Iso E.fss) (j : ℤ) :
    (D.gr j).char = (E.gr j).char := by
  simpa only [gr_fss, FRep.char_fss] using (h.gr j).char

theorem char_top_of_fss (h : D.fss.Iso E.fss) (m : ℕ) :
    (D.top m).char = (E.top m).char := by
  simpa only [top_fss, FRep.char_fss] using (h.top m).char

end Iso

section
include hb

theorem char_eq_gr : D.r.char =
    (FRep.pi fun j : Finset.Ioo (-(b:ℤ)) b => D.gr j).char := by
  have h := D.split_fss.r_iso_gr (b := b) hb
  simpa only [char_fss, FRep.char_pi, gr_fss, FRep.char_fss] using h.char

theorem char_eq_top : D.r.char =
    (FRep.pi fun m : Fin b =>
      FRep.pi fun i : Fin (m.val+1) => (D.top m).tateWeil i.val).char :=
  (D.iso_fss_model hb).char_of_fss

theorem char_coinv : D.coinv.char = (FRep.pi fun m : Fin b => D.top m).char := by
  rw [(D.iso_fss_model hb).char_coinv_of_fss]
  apply FRep.Iso.char
  unfold model
  exact (coinv_pi _).trans (.pi fun _ => coinv_string ..)

theorem char_ker : D.ker.char =
    (FRep.pi fun m : Fin b => (D.top m).tateWeil m.val).char := by
  rw [(D.iso_fss_model hb).char_ker_of_fss]
  apply FRep.Iso.char
  unfold model
  exact (ker_pi _).trans (.pi fun _ => ker_string ..)

theorem roots_eq_gr (g : W) : D.r.roots g =
    ∑ j ∈ Finset.Ioo (-(b:ℤ)) b, (D.gr j).roots g := by
  rw [FRep.roots_eq_of_char_eq (D.char_eq_gr hb), FRep.roots_pi]
  exact Finset.sum_attach _ (fun j => (D.gr j).roots g)

theorem roots_eq_top (g : W) : D.r.roots g =
    ∑ m : Fin b, ∑ i : Fin (m.val+1), ((D.top m).tateWeil i.val).roots g := by
  simp only [FRep.roots_eq_of_char_eq (D.char_eq_top hb), FRep.roots_pi]

theorem roots_coinv (g : W) : D.coinv.roots g =
    ∑ m : Fin b, (D.top m).roots g := by
  rw [FRep.roots_eq_of_char_eq (D.char_coinv hb), FRep.roots_pi]

theorem roots_ker (g : W) : D.ker.roots g =
    ∑ m : Fin b, ((D.top m).tateWeil m.val).roots g := by
  rw [FRep.roots_eq_of_char_eq (D.char_ker hb), FRep.roots_pi]

end

theorem isSubquotient_coinv : D.coinv.IsSubquotient D.r :=
  D.ses_range_coinv.isSubquotient_right

theorem embeds_ker : D.ker.Embeds D.r := D.r.embeds_sub _

theorem roots_coinv_le (g : W) : D.coinv.roots g ≤ D.r.roots g :=
  D.isSubquotient_coinv.roots_le g

theorem roots_ker_le (g : W) : D.ker.roots g ≤ D.r.roots g :=
  D.embeds_ker.roots_le g

theorem roots_gr_le (j : ℤ) (g : W) : (D.gr j).roots g ≤ D.r.roots g :=
  (D.isSubquotient_gr j).roots_le g

theorem roots_top_le_coinv (m : ℕ) (g : W) :
    (D.top m).roots g ≤ D.coinv.roots g :=
  (D.isSubquotient_top m).roots_le g

theorem roots_top_le (m : ℕ) (g : W) : (D.top m).roots g ≤ D.r.roots g :=
  (D.roots_top_le_coinv m g).trans (D.roots_coinv_le g)

omit [Field k] [CharZero k] in
private theorem le_sum {ι : Type*} [Fintype ι] {f : ι → Multiset k} {x : Multiset k}
    (i : ι) (h : x ≤ f i) : x ≤ ∑ j, f j :=
  h.trans (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))

theorem roots_tail_le (m : ℕ) (g : W) :
    ((D.top m).tateWeil m).roots g ≤ D.ker.roots g := by
  rw [D.roots_ker (D.N_pow_large (le_max_right (m+1) _))]
  refine le_sum ⟨m, by omega⟩ ?_
  dsimp only
  exact le_rfl

theorem roots_position_le (m : ℕ) (i : Fin (m+1)) (g : W) :
    ((D.top m).tateWeil i.val).roots g ≤ D.r.roots g := by
  rw [D.roots_eq_top (D.N_pow_large (le_max_right (m+1) _))]
  refine le_sum ⟨m, by omega⟩ ?_
  dsimp only
  exact le_sum i le_rfl

variable {x : k} {g : W}

theorem mem_roots_iff_gr :
    x ∈ D.r.roots g ↔ ∃ j, x ∈ (D.gr j).roots g := by
  refine ⟨?_, fun ⟨j, h⟩ => Multiset.mem_of_le (D.roots_gr_le j g) h⟩
  rw [D.roots_eq_gr D.N_pow_dim, Multiset.mem_sum]
  exact fun ⟨j, _, h⟩ => ⟨j, h⟩

theorem mem_roots_iff_top :
    x ∈ D.r.roots g ↔
      ∃ (m : ℕ) (i : Fin (m+1)), x ∈ ((D.top m).tateWeil i.val).roots g := by
  refine ⟨?_, fun ⟨m, i, h⟩ => Multiset.mem_of_le (D.roots_position_le m i g) h⟩
  simp only [D.roots_eq_top D.N_pow_dim, Multiset.mem_sum, Finset.mem_univ, true_and]
  exact fun ⟨m, h⟩ => ⟨m.val, h⟩

theorem mem_roots_coinv_iff :
    x ∈ D.coinv.roots g ↔ ∃ m, x ∈ (D.top m).roots g := by
  refine ⟨?_, fun ⟨m, h⟩ => Multiset.mem_of_le (D.roots_top_le_coinv m g) h⟩
  rw [D.roots_coinv D.N_pow_dim, Multiset.mem_sum]
  exact fun ⟨m, _, h⟩ => ⟨m.val, h⟩

theorem mem_roots_ker_iff :
    x ∈ D.ker.roots g ↔ ∃ m, x ∈ ((D.top m).tateWeil m).roots g := by
  refine ⟨?_, fun ⟨m, h⟩ => Multiset.mem_of_le (D.roots_tail_le m g) h⟩
  rw [D.roots_ker D.N_pow_dim, Multiset.mem_sum]
  exact fun ⟨m, _, h⟩ => ⟨m.val, h⟩

end OAI.NumberTheory.Langlands.WD
