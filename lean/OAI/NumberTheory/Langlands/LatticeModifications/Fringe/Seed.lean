module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Aspen

/-!
# Basis witness extending a prescribed nonmember
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Witness

variable {p n : ℕ} [Fact p.Prime]
  {A B : Type} [CommRing A] [CommRing B]
  {ι : Type} [Fintype ι]
local notation "Te" => WittVector.teichmuller p
local notation "W" => WittVector p
local notation "V" => Vec p n

variable {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
  {L M N : Lat p n K} {d : ℕ}

/-- Good over all extensions. -/
def Seed (L : Lat p n K) (w : ι → V K) : Prop :=
  ∀ (F : Type) [Field F] [ZeroCast F p] [PerfectRing F p] (φ : K →+* F),
    Good (L.map φ) (map φ ∘ w)

lemma Seed.good {w : ι → V K} (h : Seed L w) : Good L w := by
  simpa [Function.comp_def] using h K (RingHom.id K)

lemma Seed.cons {w : Fin d → V K} (h : Seed L w)
    (hn : L ≤ N) (hn' : N ≤ Lat.std ..) (hw : ∀ i, w i ∈ bole N)
    {v} (hv : v ∉ bole N) : Seed L (Fin.cons v w) := by
  intro F _ _ _ φ z hz
  rw [Fin.comp_cons, mix_cons, in_bole] at hz
  have tail := bole_mix (w := map φ ∘ w) (fun i => bole_map φ (hw i)) (z ∘ Fin.succ)
  have head := (bole (N.map φ)).sub_mem (bole_mono (Lat.map_mono φ hn) hz) tail
  rw [add_sub_cancel_right] at head
  have e : z 0 = 0 := by
    by_contra hx
    exact hv (bole_reflect hn' (bote hx head))
  rw [e, WittVector.teichmuller_zero, zero_smul, zero_add] at hz
  have f := h F φ _ hz
  funext i
  cases i using Fin.cases
  · exact e
  · rename_i i; exact congrFun f i

lemma strain {d} (h : L ≤ M) (gap : M.mass - L.mass = (d:ℤ) + 1) (hd : 0 ≤ d) :
    ∃ N, Lat.Down 1 M N ∧ L ≤ N := by
  have hlt : L < M := lt_of_le_of_ne h (by rintro rfl; omega)
  exact Lat.cut (show L.sub < M.sub from hlt)

/-- Extend a prescribed nonmember, if applicable. -/
lemma seed_extend (h : L ≤ M) (hs : M ≤ Lat.std ..)
    (gap : M.mass - L.mass = d) (x : V K) :
    ∃ w : Fin d → V K, Seed L w ∧ (∀ i, w i ∈ bole M) ∧
      (x ∈ bole M → x ∉ bole L → ∃ i, w i = x) := by
  induction d generalizing M with
  | zero =>
    obtain rfl := Lat.eq_of_le_mass h (by omega)
    refine ⟨0, ?_, fun i => Fin.elim0 i, fun y hy => (hy y).elim⟩
    intro F _ _ _ φ z hz
    exact Subsingleton.elim ..
  | succ d ih =>
    obtain ⟨N, hd, hn⟩ := strain (d := d) h (by omega) (by omega)
    have hm := hd.mass
    have hnm := (Lat.down_iff.mp hd).1
    have hns := hnm.trans hs
    obtain ⟨w, seed, hw, hx⟩ := ih hn hns (by omega)
    have : ¬ bole M ≤ bole N := fun hle => by
      have := Lat.mass_mono ((bole_le hs).mp hle)
      omega
    have : ∃ v ∈ bole M, v ∉ bole N ∧ (x ∈ bole M → x ∉ bole N → v = x) := by
      by_cases hy : x ∈ bole M ∧ x ∉ bole N
      · exact ⟨x, hy.1, hy.2, fun _ _ => rfl⟩

      · obtain ⟨v, a, b⟩ := SetLike.not_le_iff_exists.mp this
        exact ⟨v, a, b, fun a' b' => (hy ⟨a',b'⟩).elim⟩
    obtain ⟨v,hv,hvn,hvx⟩ := this
    refine ⟨Fin.cons v w, seed.cons hn hns hw hvn, ?_, fun hy hy' => ?_⟩
    · intro i
      cases i using Fin.cases
      · exact hv
      · rw [Fin.cons_succ]; exact bole_mono hnm (hw _)
    · by_cases hx' : x ∈ bole N
      · obtain ⟨i,hi⟩ := hx hx' hy'
        exact ⟨i.succ, by simpa using hi⟩
      · exact ⟨0, hvx hy hx'⟩

lemma seed_exists (hs : L ≤ Lat.std ..) (gap : L.mass = -(d:ℤ)) :
    ∃ w : Fin d → V K, Seed L w := by
  obtain ⟨w,hw,_⟩ := seed_extend (d := d) hs le_rfl (by simp [gap]) 0
  exact ⟨w,hw⟩

/-- Witnesses distinguish endpoints at fixed mass. -/
lemma seed_distinct (hs : L ≤ Lat.std ..) (gap : L.mass = -(d:ℤ))
    (hs' : M ≤ Lat.std ..) (gap' : M.mass = -(d:ℤ)) (ne : L ≠ M) :
    ∃ w : Fin d → V K, Good L w ∧ ¬ Good M w := by
  have : ¬ bole M ≤ bole L := fun h =>
    ne (Lat.eq_of_le_mass ((bole_le hs').mp h) (by omega)).symm
  obtain ⟨x,hx,hx'⟩ := SetLike.not_le_iff_exists.mp this
  obtain ⟨w,hw,_,hwx⟩ := seed_extend (d := d) hs le_rfl (by simp [gap]) x
  obtain ⟨i,hi⟩ := hwx (bole_std x) hx'
  refine ⟨w,hw.good,fun h => ?_⟩
  have := congrFun (h (Pi.single i 1) (by simpa [in_bole, hi])) i
  simp at this

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
