module

public import OAI.NumberTheory.RankCircuits.XL.Gal.WildFixed
public import OAI.NumberTheory.RankCircuits.XL.Gal.FlatSign
public import OAI.NumberTheory.RankCircuits.XL.Gal.Auxiliary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

namespace Still

variable {p q : Nat.Primes} {r : LRes p q}

lemma profile_select (L : LodeLaw r) (b : Gauge r) {V : Lifting r} (hv : V.Solid) :
    ∃ f, b.Generates f ∧ ∀ W, f W ≠ 0 ↔ W.profile = V.profile := by
  obtain ⟨P,hP⟩ := L.selector V hv
  refine ⟨fun W => FreeAlgebra.lift ℤ_[p] W.tr P, ?_, hP⟩
  clear hP
  intro ι _ R z hz
  change (fun i => FreeAlgebra.lift ℤ_[p] (z i).tr P) ∈ R
  induction P using FreeAlgebra.induction with
  | grade0 a => simp only [AlgHom.commutes]; exact sample_ink _ _
  | grade1 g => simp only [FreeAlgebra.lift_ι_apply]; exact b.traces_of_slice hz g
  | mul _ _ h k => simp only [map_mul]; exact R.mul_mem h k
  | add _ _ h k => simp only [map_add]; exact R.add_mem h k

lemma st_select (L : LodeLaw r) (b : Gauge r)
    {s} {V : Lifting r} (hs : V.Solid) (hv : V.StSign s) (hu : ¬ V.Ur) :
    ∃ f, b.Generates f ∧ f V ≠ 0 ∧ ∀ W, f W ≠ 0 → W.StSign s := by
  obtain ⟨g,hg,ng⟩ : ∃ g ∈ inertia q, (b.slice V).rho g ≠ 1 := by
    by_contra! h
    exact hu ((b.slice_ur V).mp h)
  obtain ⟨i,j,e⟩ : ∃ i j, ((b.slice V).rho g - 1) i j ≠ 0 := by
    by_contra! h
    exact ng (sub_eq_zero.mp (Matrix.ext h))
  obtain ⟨f,hf,h⟩ := profile_select L b hs
  refine ⟨fun W => f W * ((b.slice W).rho g - 1) i j *
    (W.tr (frob q) + ((s : ℤ) : QL p) * (q.val+1)), ?_, ?_, ?_⟩
  · intro ι _ R z hz
    exact R.mul_mem (R.mul_mem (hf hz) (R.sub_mem (hz g i j) (MatIn.one i j)))
      (R.add_mem (b.traces_of_slice hz _) (R.mul_mem (intCast_mem _ _)
        (R.add_mem (natCast_mem _ _) R.one_mem)))
  · apply mul_ne_zero (mul_ne_zero ((h V).mpr rfl) e)
    rw [hv.2, ← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero
      (Int.cast_ne_zero.mpr s.ne_zero)
      (by exact_mod_cast Nat.succ_ne_zero q.val))
  · intro W ne
    rw [mul_ne_zero_iff, mul_ne_zero_iff] at ne
    obtain ⟨⟨nf,ni⟩,nt⟩ := ne
    obtain ⟨t,ht⟩ := L.two_st W (((h W).mp nf).trans hv.1)
      (fun u => ni (by rw [(b.slice_ur W).mpr u g hg, sub_self]; rfl))
    have he : t = s ∨ t = -s := by
      rcases Int.units_eq_one_or t with rfl|rfl <;>
        rcases Int.units_eq_one_or s with rfl|rfl <;> simp
    rcases he with rfl|rfl
    · exact ht
    · exact (nt (by rw [ht.2, Units.val_neg, Int.cast_neg, neg_mul, neg_add_cancel])).elim

theorem away [Inertia] (hp : 3 ≤ (p : ℕ)) (hne : q ≠ p) (r : LRes p q) :
    ∃ b : Gauge r, b.Away := by
  have L := Inertia.laws hp hne r
  obtain ⟨b,hb⟩ := Gauge.exists_sharp r
  refine ⟨b, {
    ur := fun _ => ur_chart hne hb
    st := ?_
    st_select := fun _ => st_select L b
    interface := ?_
    profile := profile_chart hne (residue_two hp) hb
    profile_select := profile_select L b
  }⟩
  · intro hur s V _ hv
    by_cases hs : Scalar (r.rho (frob q))
    · exact st_flat L hne b hur hs hv
    · exact st_regular L hne (residue_two hp) hb hur hs
  · intro hur s V hs hv
    obtain ⟨W,hw,hu,hs⟩ := L.interface V hur hs hv
    exact ⟨W,hw,hs,hu⟩

end Still

theorem loom [TW] [AtP] [Inertia] : Loom where
  trace_gen := Packet.trace_gen
  gauges {p q} hp r := by
    by_cases he : q = p
    · subst q
      obtain ⟨b,hb⟩ := AtP.chart hp r
      exact ⟨b, fun _ => hb, fun h => (h rfl).elim⟩
    · obtain ⟨b,hb⟩ := Still.away (by omega) he r
      exact ⟨b, fun h => (he h).elim, fun _ => hb⟩
  auxiliary := Auxiliary.auxiliary

end OAI.NumberTheory.RankCircuits.XL.Gal
