module

public import OAI.NumberTheory.RankCircuits.Freeze.Dock
public import OAI.NumberTheory.RankCircuits.Harp.Reprise

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square

set_option synthInstance.maxSize 4096

variable {E : Env} {z : Archive}

@[internal] def pull (s : Move) (Γ : Gamma E) : Gamma E :=
  opack fun i => pullPole s (Γ i)

theorem pull_apply (s) (Γ : Gamma E) (i) :
    pull s Γ i = pullPole s (Γ i) := by standardize; rfl

variable (a : Duet) (Γ : Gamma E) (c : ℕˢ) (y : Strings E) (σ : (field E).Gal)

theorem padNotes_pull (s ρ x) :
    padNotes ρ (pull s Γ) x = padNotes ρ Γ (moveTone s x) := by
  apply arr_ext; intro i
  rw [padNotes_apply,padNotes_apply,pull_apply,oneRow_moveTone]
  standardize; rfl

theorem dock_pull (s : Move) :
    dock a Γ c y σ * (field E).pm (moveActor E s) =
    (field E).pm (moveActor E s) * dock a (pull s Γ) c y σ := by
  rw [dock_split,dock_split,sky_assoc,← play_reprise, ← sky_assoc, ← NF.pm_mul,
    (spiral_move ..).eq,NF.pm_mul,sky_assoc]
  congr 3
  apply arr_ext; intro x
  rw [reprise_apply,icomp_apply,icomp_apply,padNotes_pull]

theorem pm_pluck_comm (d : HPerm (Actor E)) (v : Cord) (f)
    (h : ∀ x, Commute d (actorShift (strikeCord v x))) :
    (field E).pm d * play (pluck (recall E v) f) =
      play (pluck (recall E v) f) * (field E).pm d := by
  apply NF.pm_transport
  intro i j
  change ∀ _, _ * _ = _ * _ at h
  standardize with h
  classical
  rw [Rack.play_recall,Rack.play_recall]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Equiv.trans_apply d, ← h, Equiv.trans_apply]
  simp only [d.injective.eq_iff]

theorem swivel_flat (g : Tone E) (v : Stroke E)
    (h : ∀ b j, v b (ipair (duetRow a 0) j) = 0) :
    Commute (spiral a (plain g)) (actorShift v) := by
  change _ * _ = _ * _
  standardize with h
  apply Equiv.ext; rintro ⟨b,x⟩
  exact Prod.ext rfl (DFunLike.congr_fun (Wire.spin_plain_flat a (v b) g (h b)).eq x)

theorem spiral_pluck_plain (g : Tone E) {ρ} (ne : ρ ≠ duetRow a 0) (v f) :
    (field E).pm (spiral a (plain g)) * play (pluck (oneRow E ρ v) f) =
      play (pluck (oneRow E ρ v) f) * (field E).pm (spiral a (plain g)) := by
  apply pm_pluck_comm
  intro x
  apply swivel_flat
  intro b j
  standardize with ne
  simp [Rack.strikeCord,Rack.insertCord,Ne.symm ne]

theorem dock_pluck {ρ} (ne : ρ ≠ duetRow a 0) (v f) :
    dock a Γ c y σ * play (pluck (oneRow E ρ v) f) =
      play (pluck (oneRow E ρ v) f) * dock a Γ c y σ := by
  rw [dock_split,sky_assoc,Harp.play_comm,← sky_assoc,spiral_pluck_plain _ _ ne,sky_assoc]

private theorem shift_col {G K L B : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq L] [Field K] (s : Spectral.Shift G L B) (χ : Bichar G K)
    (u v : B × G → K) (i j : L) (e : ∀ x, u (s.color j,x) = v (s.color j,x)) :
    s.mat χ u i j = s.mat χ v i j := by
  rw [Spectral.Shift.mat,Spectral.Shift.mat,Matrix.of_apply,Matrix.of_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  split
  · subst i
    rw [s.inv]
    congr 2
    exact funext e
  · rfl

theorem play_col (u v : Line E) (i j : Actor E)
    (e : ∀ p, ifst p = ifst j → u p = v p) :
    play u i j = play v i j := by
  standardize with e
  classical
  rw [Rack.play_eq,Rack.play_eq]
  exact @shift_col _ _ _ _ _ (_) _ _ _ _ _ _ _ _ (fun x => e (_,x) rfl)

theorem padNotes_congr {Γ Γ' : Gamma E} (ρ p)
    (e : ∀ i, Γ i (ifst p) = Γ' i (ifst p)) :
    padNotes ρ Γ p = padNotes ρ Γ' p := by
  standardize with e
  funext i; rw [Loom.readout,Loom.readout,Rack.oneRow_apply,Rack.oneRow_apply,e]

theorem dock_col {Γ Γ' : Gamma E} (j : Actor E)
    (e : ∀ k, Γ k (ifst j) = Γ' k (ifst j)) (i) :
    dock a Γ c y σ i j = dock a Γ' c y σ i j := by
  rw [dock_split,dock_split]
  have s : Function.Surjective (spiral a (plain (swivel σ))) := by
    intro x
    standardize
    exact Equiv.surjective _ x
  obtain ⟨i,rfl⟩ := s i
  rw [NF.pm_mul_apply,NF.pm_mul_apply]
  apply play_col
  intro p eq
  rw [icomp_apply,icomp_apply]
  exact congrArg _ (padNotes_congr _ _ (fun k => by rw [eq,e]))

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
