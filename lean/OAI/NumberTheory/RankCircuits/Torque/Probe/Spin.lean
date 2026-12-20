module
public import OAI.NumberTheory.RankCircuits.NSA.Named

public import OAI.NumberTheory.RankCircuits.Torque.Probe.Diagonal
public import OAI.NumberTheory.RankCircuits.Rectangle.Gauges
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff
public import OAI.NumberTheory.RankCircuits.Freeze.Torch

@[expose] public section
noncomputable section



namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

open NSA Growth Square EC

namespace Keys
open Matrix

lemma chip_norm {E : Env} (j : Job E) (q b : Board j) {p} (v : FinEmb j.K p) :
    ‖v (chip j q b)‖ = 1 :=
  Spectral.abs_chi (tone j) (Place.fin ⟨_,v⟩).abs b q

lemma chip_spin {E : Env} {j : Job E} {S L : Type}
    [Fintype S] [Fintype L] [DecidableEq (S × L)] [ff : Fintype (S × L)] (a : Action j L)
    (p : Nat.Primes) :
    ∃ (d : L → Board j) (M N : Matrix (S × L) (S × L) j.K),
      (∀ (v : FinEmb j.K p) i j, ‖v (M i j)‖ ≤ 1) ∧
      (∀ (v : FinEmb j.K p) i j, ‖v (N i j)‖ ≤ 1) ∧
      M * N = ((Nat.card (Board j) : j.K) • (1 : Matrix _ _ _)) ∧
      (∀ (q : Board j) (k : S → ℤ),
        Pas.bundle (fun s => mat a (chip j (k s • q))) * M =
          M * diagonal (fun i : S × L => chip j q (d i.2) ^ k i.1)) ∧
      (∀ B, Pas.strand L B * M = M * Pas.strand L B) := by
  classical
  obtain rfl : ff = instFintypeProd S L := Subsingleton.elim ..
  obtain ⟨d,M,N,h,u,_,w⟩ := a.diagonalize (tone_perfect j)
  have vn (v : FinEmb j.K p) : IsNonarchimedean (Place.fin ⟨_,v⟩).abs := by
    intro x y
    change ‖v (x+y)‖ ≤ max ‖v x‖ ‖v y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  refine ⟨fun i => (d i).2,Pas.bundle (fun _ => M),Pas.bundle (fun _ => N), ?_,?_,?_,?_,?_⟩
  · intro v i j
    rw [Pas.bundle_apply]
    split
    · exact (w _ (vn v) ..).1
    · simp
  · intro v i j
    rw [Pas.bundle_apply]
    split
    · exact (w _ (vn v) ..).2
    · simp
  · rw [← Pas.bundle_mul, Nat.card_eq_fintype_card]
    ext ⟨s,i⟩ ⟨t,k⟩
    simp [Pas.bundle_apply,u,one_apply,ite_and]
  · intro q k
    have e (s) := h (fun u => chip j (k s • q) u.2)
    simp only [Function.comp_def, chip, Bichar.zsmul_right] at e
    rw [← Pas.bundle_mul]
    ext ⟨s,i⟩ ⟨t,k⟩
    rw [Pas.bundle_apply, mul_diagonal, Pas.bundle_apply]
    simp only [mat_eq, chip, Bichar.zsmul_right,e]
    split
    · subst t; rw [mul_diagonal]
    · rw [zero_mul]
  · intro B; exact Pas.strand_slide _ _ _ (by intros; rfl)

end Keys


variable (z : Archive)

@[internal] def core : z.main.L ⟶ᵢ Rest z := ★(Prod.snd)

@[internal] def charge (k : Steps z) : z.main.L ⟶ᵢ fixed ℤ := ★(fun i => k i.1)

namespace Torch
variable {z}
variable (T : Torch z)

@[internal] def wave (d : Rest z ⟶ᵢ Sensor z.E) :
    Rest z ⟶ᵢ z.main.k.Gal ⟶ᵢ z.main.k.K :=
  ★[j := job z.E,y := T.y](fun i σ => Keys.chip j (Keys.gauge j y σ) (d i))

lemma spin_frame (p : HPrime) :
    ∃ d, ∃ M N : z.main.mat,
      z.main.k.IntegralAt p M ∧
      z.main.k.IntegralAt p N ∧
      M * N = z.main.natMat (groupOrder z.E) ∧
      (∀ k,
        T.branch (T.pivot k) * z.main.vert M =
          z.main.vert M * z.main.spin (T.wave d) (core z) (charge z k)) ∧
      (∀ B : Pas.zMat z.Spect, z.k.hawser (Rest z) B * M = M * z.k.hawser (Rest z) B) := by
  have l := (inferInstance : HFinite (Rest z))
  have s := (inferInstance : HFinite z.Spect)
  std_named [L := Rest z, S := z.Spect, a := T.keys] with s l
  let := @Fintype.ofFinite _ s
  let := @Fintype.ofFinite _ l
  classical

  let := Classical.typeDecidableEq (S × L)
  obtain ⟨d,M,N,h,e,D,F,G⟩ := Keys.chip_spin (S := S) (ff := Fintype.ofFinite (S × L)) a p
  refine ⟨d,M,N,h,e,D, ?_,?_⟩
  · intro k
    funext σ
    exact F _ _
  · intro B
    exact G _

end Torch
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
