module

public import OAI.NumberTheory.Langlands.Panel.PanelNormalize
import OAI.NumberTheory.Langlands.Traffic

/-! Relabeling panels. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Panel

variable {Ω Ω' : Type}
variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]

@[instance_reducible]
def relabel (P : Panel Ω C D) (e : Ω ≃ Ω') : Panel Ω' C D where
  J := P.J
  proj p x t := P.proj (p.comap e) x t
  gate f := P.gate (e.trans (f.trans e.symm))
  rate := P.rate
  rate_nonneg := P.rate_nonneg
  laws :=
    { idem _ _ _ _ := P.laws.idem ..
      lower _ _ _ _ he _ _ h _ :=
        P.laws.lower _ _ (congrArg (·.comap e) he) h _
      comm _ _ _ _ _ _ := P.laws.comm ..
      gate_one X := by
        have h : e.trans ((1 : Equiv.Perm Ω').trans e.symm) = 1 := by ext; simp
        dsimp only
        rw [h]
        exact P.laws.gate_one X
      gate_mul f g X := by
        have h : e.trans ((f * g).trans e.symm) =
            e.trans (f.trans e.symm) * e.trans (g.trans e.symm) := by ext; simp
        dsimp only
        rw [h]
        exact P.laws.gate_mul ..
      gate_proj p x t f X := by
        dsimp only
        rw [P.laws.gate_proj]
        have h : (p.comap e).comap (e.trans (f.trans e.symm)) = (p.comap f).comap e := by
          have h : (e.trans (f.trans e.symm)).trans e = e.trans f := by ext; simp
          exact congrArg (p.comap ·) h
        rw [h] }
  exactJ := P.exactJ
  len_J := P.len_J
  rank_proj p x t X := P.rank_proj (p.comap e) x t X
  rank_pair p x y := P.rank_pair (p.comap e) x y

@[simp] lemma rate_relabel (P : Panel Ω C D) (e : Ω ≃ Ω') :
    (P.relabel e).rate = P.rate := rfl

lemma slice_relabel (P : Panel Ω C D) (e : Ω ≃ Ω') (X) (z : BookPoint Ω') (t) :
    (P.relabel e).slice X z t = P.slice X (z.comap e) t := by
  obtain ⟨_, _, _, _, rfl⟩ := z.exists_page
  rw [← Page.point_comap, slice_point, slice_point]
  rfl

@[instance_reducible]
def Normal.relabel {rate} (B : Normal Ω rate) (e : Ω ≃ Ω') : Normal Ω' rate where
  C := B.C
  D := B.D
  panel := B.panel.relabel e
  X := B.X
  len_X := B.len_X
  rate_eq := B.rate_eq

variable [BookAPI] [LengthComplete D]

lemma book_relabel_apply (P : Panel Ω C D) (e : Ω ≃ Ω') (X) (z : BookPoint Ω') :
    (P.relabel e).book X z = (P.book X).relabel e z := by
  rw [Book.relabel_apply]
  exact Score2.ext (funext fun t => by rw [ge_book, slice_relabel, ge_book])

variable [Finite Ω] [Finite Ω'] [Nonempty Ω] [Nonempty Ω']

lemma Sparse.relabel {P : Panel Ω C D} (h : P.Sparse) (e : Ω ≃ Ω') :
    (P.relabel e).Sparse := by
  intro X r s
  rw [book_relabel_apply, book_relabel_apply, book_rate, rate_relabel]
  simpa only [Book.rate_relabel, book_rate] using (h X).relabel e r s

lemma Sparse.left {P : Panel (Ω × Ω') C D} (h : P.Sparse) :
    P.left.Sparse := by
  intro X r s
  rw [book_left_apply, book_left_apply, book_rate, rate_left]
  simpa only [Book.rate_left, book_rate] using (h X).left r s

end OAI.NumberTheory.Langlands.Panel
