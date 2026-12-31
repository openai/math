module

public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# The triangular matrix and its rank identity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {C D : Ac} {X Y Z W : C}

/-- Block lower triangular. -/
def tri (f : Mor X Y) (h : Mor X W) (g : Mor Z W) : Mor (bip X Z) (bip Y W) :=
  bip.lift (bip.fst ≫ₐ f) (bip.desc h g)

namespace tri
variable (f : Mor X Y) (h : Mor X W) (g : Mor Z W)

theorem fst : tri f h g ≫ₐ bip.fst = bip.fst ≫ₐ f := bip.lift_fst ..
theorem snd : tri f h g ≫ₐ bip.snd = bip.desc h g := bip.lift_snd ..

theorem inl : bip.inl ≫ₐ tri f h g = bip.lift f h := by simp [tri,bip.seq_lift]

theorem inr : bip.inr ≫ₐ tri f h g = g ≫ₐ bip.inr :=
  bip.ext_in (by simp [fst]) (by simp [snd])

theorem map (F : AF C D) :
    F.map (tri f h g) ≫ₐ (F.bipIso ..).hom =
      (F.bipIso ..).hom ≫ₐ tri (F.map f) (F.map h) (F.map g) := by
  refine bip.ext_in ?_ ?_
  · simp only [Mor.seq_assoc, AF.bipIso_hom_fst, fst, AF.bipIso_hom_fst_seq, ← F.map_seq]
  · simp only [Mor.seq_assoc, AF.bipIso_hom_snd, snd, ← F.map_seq]
    rw [← F.bipIso_desc,IsoA.hom_inv_seq]

variable [Abel C]

theorem ker_iff {v} :
    tri f h g v = 0 ↔ f (bip.fst.act v) = 0 ∧ h (bip.fst.act v) + g (bip.snd.act v) = 0 := by
  simp [tri]

theorem fst_ker :
    bip.fst.push (tri f h g).ker = f.ker ⊓ h.pull g.range := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨a,b⟩ := (ker_iff ..).mp hv
    exact ⟨a,-(bip.snd.act v),by rw [Mor.map_neg]; exact (eq_neg_of_add_eq_zero_left b).symm⟩
  · rintro ⟨hx,z,hz⟩
    refine ⟨bip.pair x (-z), (ker_iff ..).mpr ?_, bip.fst_pair ..⟩
    rw [bip.fst_pair,bip.snd_pair,Mor.map_neg,hz]
    exact ⟨hx, add_neg_cancel _⟩

theorem ker_vert :
    (tri f h g).ker ⊓ bip.fst.ker = (⊥ : Sb X).prod g.ker := by
  ext v
  simp only [Sb.mem_inf,Mor.mem_ker,ker_iff,Sb.mem_prod,Sb.mem_bot]
  by_cases e : bip.fst.act v = 0 <;> simp [e]

theorem rk [Measured C] :
    (len C).rk (tri f h g) =
      (len C).rk f + (len C).rk g + gap (h.push f.ker) g.range := by
  have a := (len C).sb_push_add bip.fst (tri f h g).ker
  rw [fst_ker,ker_vert,Length.sb_prod,Length.sb_bot] at a
  have b := (len C).ker_add_rk (tri f h g)
  rw [Length.bip] at b
  rw [Mor.gap_gc,gap,Sb.rk_eq,Sb.rk_eq]
  linarith only [a,b,(len C).ker_add_rk f,(len C).ker_add_rk g]

end tri
end OAI.NumberTheory.Langlands.Law
