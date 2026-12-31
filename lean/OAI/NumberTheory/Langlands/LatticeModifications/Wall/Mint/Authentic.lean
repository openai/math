module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Extent

/-! # Checking vouchers: degree & coverage -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG Space Counter Lab

section
open MvPolynomial

variable {k : Type} [Field k] {ι : Type} [Finite ι] {j : ℕ}

lemma homogeneous_expPart (x : ι → ℝ) :
    expPart j x ∈ homogeneousSubmodule ι ℂ j := by
  have h : (Euler.dir (rc x)).IsHomogeneous 1 := by
    change _ ∈ homogeneousSubmodule ι ℂ 1
    let := Fintype.ofFinite ι
    rw [Euler.dir_apply]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (isHomogeneous_X ℂ i))
  apply Submodule.smul_of_tower_mem
  change (Euler.dir (rc x) ^ j).IsHomogeneous j
  simpa only [one_mul] using h.pow j

lemma Node.Match.homogeneous {T : Node k} {H} {A : MvPolynomial ι ℂ} {x}
    (h : T.Match H j x A) : A.IsHomogeneous j := by
  change A ∈ homogeneousSubmodule ι ℂ j
  induction h with
  | line => exact homogeneous_expPart _
  | slice => exact Submodule.sub_mem _ (homogeneous_expPart _) (homogeneous_expPart _)
  | zero => exact Submodule.zero_mem _
  | add _ _ p q => exact Submodule.add_mem _ p q
  | smul _ _ p => exact Submodule.smul_of_tower_mem _ _ p

end

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ] {Q : Counter S σ}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    {X : Node R.k} {w : Window X Q} {s : Q.desk.Script} {j : ℕ} {α : X.E}

lemma Window.Voucher.homogeneous (h : w.Voucher s j α) {d P} (m : (d,P) ∈ s) :
    MvPolynomial.IsHomogeneous P j :=
  let ⟨_,e,_⟩ := h.witness
  (e m (w.view.fromRestrict (Q.X.red (Q.extent d)).ι) (reduced_red _) (fun y =>
    (range_red _).subset ⟨y,rfl⟩)).homogeneous

lemma Window.Voucher.covers (h : w.Voucher s j α) (a : Q.Healthy) (y : Q.X.Pt) :
    ∃ d P, (d,P) ∈ s ∧ y ∈ Q.extent d := by
  have i : Q.extent Q.desk.top ⊆ Q.extent (s.map Prod.fst).sum :=
    Set.preimage_mono ((Q.costs.dom a.good.toRegular a.rows.some _ _).mp h.eligible.sound.cover)
  have t := i (show y ∈ Q.extent Q.desk.top by rw [a.extent_top]; trivial)
  clear i h
  induction s with
  | nil => simp [a.extent_zero] at t
  | cons p _ ih =>
      rw [List.map_cons,List.sum_cons,a.extent_add] at t
      rcases t with t|t
      · exact ⟨p.1,p.2,List.mem_cons_self,t⟩
      · obtain ⟨_,_,m,g⟩ := ih t
        exact ⟨_,_,List.mem_cons_of_mem _ m,g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
