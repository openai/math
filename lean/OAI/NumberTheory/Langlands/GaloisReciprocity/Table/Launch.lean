module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.TableAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Snap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Service
public import OAI.NumberTheory.Langlands.GaloisReciprocity.StationAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Dye

/-!
# Load into a world
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections

lemma launch [StationAPI] [ServiceAPI]
    {R : Type} [CommRing R] [Finite R] [Nontrivial R]
    {t : Terrain} {c : Nat.Primes → ℤ → R} {r k : ℕ} (h : Loads t r c k) :
    ∃ (W : Campus t) (L : ℝ), W.World ∧ 2*t.L ≤ L ∧ W.Theater L ∧
      ∃ (D : W.Kiosk) (C : Chamber R k D.F.Single), Chamber.Loaded D.toDesk C c r := by
  obtain ⟨B, _, L, T, _, e, v, m, _, _, _, X, h⟩ := h
  obtain ⟨a,s⟩ := ServiceAPI.service t v m
  let J : FBand L := ⟨0,t.L,t.L_pos,by linarith [t.L_pos]⟩
  have hj : J.len < 2*t.L := by simp only [J, FBand.len]; linarith [t.L_pos]
  have : Nonempty (Page t L) :=
    ⟨⟨⟨⟨J,1,zero_lt_one⟩,hj⟩,_,lt_add_one _⟩⟩
  obtain ⟨W,w,host,th⟩ := StationAPI.world B t L e ⟨T,v⟩
  obtain ⟨D,u,g⟩ := host T v _ (warm t T)
  exact ⟨W,L,w,e,th,D,(a.receive u g).load (h.batch s)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
