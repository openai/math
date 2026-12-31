module

public import OAI.NumberTheory.Langlands.Recording.Layers.Basis.LayersBasis
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Recording.Layers.LayersTotal
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.BiproConcrete

/-! # Constructing a basis by row maps -/

public section

namespace OAI.NumberTheory.Langlands.Recording.Layers.Valid

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {X : C} {L : Type} [Finite L] [LinearOrder L]
  {P : Layers X L}

lemma basis_of_rows (h : P.Valid) (f : ∀ l, Mor X (P.obj l))
    (hf : ∀ l, P.inc l ≫ₐ f l = P.read l)
    (ht : ∀ l k, l < k → P.inc l ≫ₐ f k = 0) :
    ∃ e : P.Basis, ∀ l, e.row l = f l := by
  let p := bipro.lift f
  have hc (l : L) : P.cut l p.ker = ⊥ := by
    have hp : p.ker ⊔ P.span (Set.Iio l) ≤ (f l).ker :=
      sup_le (by
        rw [← bipro.lift_proj f l, Mor.ker_seq]
        exact Mor.ker_le_pull ..)
        ((P.span_le ..).mpr fun k hk => Mor.range_le_ker_iff.mpr (ht k l hk))
    rw [← le_bot_iff, cut, Mor.push_le_iff, Mor.pull_bot, ← hf, Mor.ker_seq]
    exact Mor.pull_mono _ hp
  let := Fintype.ofFinite L
  have hp : p.Monic := by
    rw [Mor.monic_iff_ker, ← (len_faithful C).sb_eq_zero, ← h.sum_sb_cut]
    simp [hc]
  have hi : p.IsIso := by
    rw [(len_faithful C).isIso_iff, (len C).rk_monic hp,
      Length.apply_bipro, h.sum_len_obj]
    exact ⟨rfl, rfl⟩
  exact ⟨⟨hi.iso,
    fun l => (congrArg (P.inc l ≫ₐ ·) (bipro.lift_proj f l)).trans (hf l),
    fun {l k} hlk => (congrArg (P.inc l ≫ₐ ·) (bipro.lift_proj f k)).trans (ht l k hlk),
    h.epic⟩, bipro.lift_proj f⟩

lemma nonempty_basis_of_split (h : P.Valid)
    (hs : ∀ {X Y : C} (i : Mor X Y), i.Monic → ∃ r, i ≫ₐ r = aid _) :
    Nonempty P.Basis := by
  choose r hr using fun l => hs _ (h.residue_monic l)
  obtain ⟨e, -⟩ := h.basis_of_rows (fun l => (P.span (Set.Iio l)).proj ≫ₐ r l)
    (fun l => by rw [← Mor.seq_assoc, ← h.read_residue, Mor.seq_assoc, hr, Mor.seq_aid])
    (fun l k hlk => by
      have : (P.inc l).range ≤ P.span (Set.Iio k) :=
        (P.span_le ..).mp le_rfl l hlk
      rw [← (P.span (Set.Iio k)).ker_proj, Mor.range_le_ker_iff] at this
      rw [← Mor.seq_assoc, this, Mor.zero_seq])
  exact ⟨e⟩

lemma basis_of_binary {P : Layers X Bool} (h : P.Valid) (e : P.Basis) (p : Mor X X)
    (hp : p ≫ₐ p = p) (hr : p.range = (P.inc false).range) :
    ∃ b : P.Basis, p ≫ₐ b.row false = b.row false ∧ p ≫ₐ b.row true = 0 := by
  have hf : P.inc false ≫ₐ p = P.inc false := by
    refine Mor.ext fun x => ?_
    have hx : P.inc false x ∈ p.range := by rw [hr]; exact ⟨x,rfl⟩
    obtain ⟨y, hy⟩ := hx
    rw [Mor.seq_apply, ← hy, ← Mor.seq_apply, hp]
  have ht : p ≫ₐ e.row true = 0 := by
    rw [← Mor.range_le_ker_iff, hr, Mor.range_le_ker_iff]
    exact e.tri (by decide)
  let f : ∀ l, Mor X (P.obj l)
    | false => p ≫ₐ e.row false
    | true => e.row true
  obtain ⟨b, hb⟩ := h.basis_of_rows f
    (by
      rintro (_|_)
      · unfold f; rw [← Mor.seq_assoc, hf]; exact e.diag _
      · exact e.diag _)
    (by
      rintro (_|_) (_|_) hlt <;> try exact e.tri hlt
      all_goals exfalso; revert hlt; decide)
  refine ⟨b, ?_⟩
  rw [hb, hb]
  exact ⟨by unfold f; rw [← Mor.seq_assoc, hp], ht⟩

end OAI.NumberTheory.Langlands.Recording.Layers.Valid
