module

public import OAI.NumberTheory.Langlands.FlagSeparation

/-! # Seed transport under scaling functors -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

open scoped Ac

variable {C D : Ac}
  {I J K : Type*} [Finite I] [Finite J] [Finite K]
  (A : AF C D)

private theorem pack_proj (P : C) (e : K ≃ J × I) (j : J) (i : I) :
    (copies.packProd P e).hom ≫ₐ bipro.proj _ (e.symm (j, i)) =
    bipro.proj _ j ≫ₐ bipro.proj _ i := by
  simp only [copies.packProd, copies.reindex, IsoA.trans, Mor.seq_assoc,
    bipro.reindex_hom_proj, bipro.flattenProd_hom_proj]

theorem pack_coherence (P : C) (e : K ≃ J × I) :
    (A.iso (copies.packProd P e)).trans (A.biproIso _) =
    ((A.biproIso _).trans (bipro.iso fun _ => A.biproIso _)).trans
      (copies.packProd (A P) e) := by
  apply IsoA.ext
  apply bipro.ext_in
  intro k
  obtain ⟨⟨j,i⟩,rfl⟩ := e.symm.surjective k
  dsimp only [AF.iso, IsoA.trans, bipro.iso_hom]
  rw [Mor.seq_assoc, AF.biproIso_hom_proj, ← A.map_seq, pack_proj,
    Mor.seq_assoc, pack_proj, Mor.seq_assoc, bipro.map_proj_seq,
    AF.biproIso_hom_proj, AF.biproIso_hom_proj_seq, A.map_seq]

variable [Abel C] [Abel D]
  {P : C} {n : ℕ}

theorem direct_along {X Y : I → C} (F : ∀ i, NFlag n (Sb (X i))) (e : ∀ i, IsoA (X i) (Y i)) :
    (direct F).along (bipro.iso e) = direct (fun i => (F i).along (e i)) := by
  ext i : 1
  exact bipro.push_prodPi _ _

variable (F : NFlag n (Sb (copies I P)))

theorem other_eq_tile : F.other = F.tile (Equiv.prodComm I I) := by
  ext k : 1
  apply Sb.ext_tuple
  intro x
  simp [other]

/-- Transport of flags on arrays. -/
def array : NFlag n (Sb (copies I (A P))) :=
  (F.transport A).along (A.biproIso _)

theorem array_tile (e : K ≃ J × I) :
    (F.tile e).array A = (F.array A).tile e := by
  rw [tile, tile, array, array,
      along_transport, along_seq, pack_coherence, ← along_seq, ← along_seq,
      ← direct_along]
  congr 2
  ext i : 1
  exact A.sub_prodPi _

theorem array_replicate :
    (F.replicate J).array A = (F.array A).replicate J := array_tile ..

theorem array_other : F.other.array A = (F.array A).other := by
  rw [other_eq_tile, other_eq_tile, array_tile]

theorem MatLoss.array [QLinear C] [QLinear D] {M : Matrix I I ℚ} {k : ℕ}
    {F : NFlag n (Sb (copies I P))} (h : F.MatLoss M k) :
    (F.array A).MatLoss M k :=
  (Loss.transport A h).along _ _ (A.biproIso_scalar P M)


variable [Measured C] [Measured D] {A} {r : ℝ}

theorem pairScale_array {m : ℕ} (G : NFlag m (Sb (copies I P))) (h : A.Scales r) :
    PairScale F G (F.array A) (G.array A) r := by
  simpa [array] using
    (F.pairScale_transport G h).seq (pairScale_along _ _ (A.biproIso _))

theorem pairScale_other (h : A.Scales r) :
    PairScale (F.replicate I) F.other ((F.array A).replicate I) (F.array A).other r := by
  rw [← array_replicate, ← array_other]
  exact pairScale_array _ _ h

theorem switchCost_array (h : A.Scales r) :
    (F.array A).switchCost = r * F.switchCost := (F.pairScale_other h).cost

theorem switchD1_array (h : A.Scales r) :
    (F.array A).switchD1 = r * F.switchD1 := (F.pairScale_other h).d1

theorem switchRms_array (h : A.Scales r) (hr : 0 < r) :
    (F.array A).switchRms = F.switchRms := (F.pairScale_other h).rms hr

end OAI.NumberTheory.Langlands.NFlag

namespace OAI.NumberTheory.Langlands

variable {C D : Ac} [Abel C] [Abel D] [Measured C] [Measured D]
  [QLinear C] [QLinear D] {B : ℕ}

theorem SeedAt.transport (hs : SeedAt C B)
    {A : AF C D} {r : ℝ} (h : A.Scales r) (hr : 0 < r) :
    SeedAt D B := by
  intro d hd I _ hi b
  obtain ⟨P,hp,n,F,hF,hf⟩ := hs d hd I hi b
  exact ⟨A P, by rw [h.len_mul]; exact mul_pos hr hp, n, F.array A,
    fun i => (hF i).array A, by rwa [F.switchRms_array h hr]⟩

theorem SeedAt.mono (hs : SeedAt C B) {B' : ℕ} (h : B ≤ B') :
    SeedAt C B' := by
  intro d hd I _ hi b
  obtain ⟨P,hp,n,F,hF,hf⟩ := hs d (h.trans hd) I hi b
  exact ⟨P,hp,n,F, fun i => NFlag.Loss.mono (hF i) (Nat.mul_le_mul_right _ h),
    hf.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _))⟩

theorem HasSeed.transport (hs : HasSeed C)
    {A : AF C D} {r : ℝ} (h : A.Scales r) (hr : 0 < r) :
    HasSeed D :=
  hs.imp fun _ hB => hB.transport h hr

end OAI.NumberTheory.Langlands

