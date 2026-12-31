module

public import OAI.NumberTheory.Langlands.LatticeModifications.SameJet
public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Jet
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil
import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis

/-! # Same jets of linear maps -/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat
open AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {l : ℕ∞}
  {R S : Type} [CommRing R] [CommRing S]
  [ZeroCast R p] [PerfectRing R p] [ZeroCast S p] [PerfectRing S p]

lemma jet_zero_iff (l : ℕ∞) (L : Lat p n R) (x : L.sub) :
    L.jet l x = 0 ↔ ∀ (m : ℕ), (m : ℕ∞) ≤ l → x.val ∈ (shrinkBy m L).sub := by
  obtain ⟨d,v,f,hf⟩ := L.rank.toFiniteProjective.exists_dual_basis
  simp only [shrink_def, mem_transport, scale_nat]
  constructor
  · intro hx m hm
    have h (i : Fin d) : (p : WittVector p R) ^ m ∣ f i x := by
      obtain ⟨g,hg⟩ := (L.isBC_jet l (JetRing.of.toSemilinearMap.comp (f i))).exists
      have h : JetRing.of (l := l) (f i x) = 0 := (hg x).symm.trans (by rw [hx, map_zero])
      rw [← JetRing.of_eq_zero_iff_dvd, ← JetRing.lower_of hm, h, map_zero]
    choose u hu using h

    have hy : (p : WittVector p R) ^ m • (∑ i, u i • v i) = x := by
      simp_rw [Finset.smul_sum, ← mul_smul, ← hu]
      exact hf x
    exact ⟨_, (∑ i, u i • v i).property, congrArg Subtype.val hy⟩
  · intro h
    have he (i : Fin d) : JetRing.of (l := l) (f i x) = 0 := by
      apply JetRing.ext
      intro j hj
      obtain ⟨y,hy,ey⟩ := h (j+1) (by exact_mod_cast Order.add_one_le_of_lt hj)
      have e : JetRing.of (l := (j+1 : ℕ)) (f i x) = 0 := by
        rw [JetRing.of_eq_zero_iff_dvd, ← show (p : WittVector p R) ^ (j+1) •
          (⟨y,hy⟩ : L.sub) = x from Subtype.ext ey, map_smul, smul_eq_mul]
        exact dvd_mul_right ..
      have H := congrArg (fun a => a.coeff j (by exact_mod_cast Nat.lt_succ_self j)) e
      rw [JetRing.coeff_of, JetRing.coeff_zero] at H ⊢
      exact H
    rw [← hf x, map_sum]
    simp only [map_smulₛₗ, he, zero_smul, Finset.sum_const_zero]



variable {L M : Lat p n R} (g : MatUnit n (Ghost p R))

def gaugeEquiv (h : L.gauge g = M) : L.sub ≃ₗ[WittVector p R] M.sub :=
  h ▸ transportEquiv (MatUnit.aut g) L

lemma gaugeEquiv_val (h : L.gauge g = M) (x : L.sub) :
    (gaugeEquiv g h x).val = MatUnit.aut g x.val := by subst M; rfl

variable (l) in
def gaugeJet (h : L.gauge g = M) : L.Jet l ≃ₗ[JetRing p l R] M.Jet l :=
  (L.isBC_jet l).compare ((M.isBC_jet l).comp (IsBC.equiv (gaugeEquiv g h)))

lemma gaugeJet_jet (h : L.gauge g = M) (x : L.sub) :
    gaugeJet l g h (L.jet l x) = M.jet l (gaugeEquiv g h x) :=
  (L.isBC_jet l).compare_apply ((M.isBC_jet l).comp (IsBC.equiv (gaugeEquiv g h))) x


lemma gaugeJet_eq_iff (h : L.gauge g = M) (g') (h' : L.gauge g' = M) :
    gaugeJet l g h = gaugeJet l g' h' ↔ L.SameJet l g g' := by
  subst M
  constructor
  · intro e
    refine ⟨h'.symm, fun m hm x hx => ?_⟩
    have hz := congrArg (· (L.jet l ⟨x,hx⟩)) e
    rw [gaugeJet_jet, gaugeJet_jet, ← sub_eq_zero, ← _root_.map_sub, jet_zero_iff] at hz
    simpa only [AddSubgroupClass.coe_sub, gaugeEquiv_val] using hz m hm
  · intro e
    refine LinearEquiv.ext fun y => ?_
    obtain ⟨x,rfl⟩ := L.jet_surjective l y
    rw [gaugeJet_jet, gaugeJet_jet, ← sub_eq_zero, ← _root_.map_sub, jet_zero_iff]
    intro m hm
    simpa only [AddSubgroupClass.coe_sub, gaugeEquiv_val] using e.sub m hm x.val x.property


lemma gaugeJet_map (h : L.gauge g = M) (f : R →+* S) {L' M' : Lat p n S}
    (hL : L.map f = L') (hM : M.map f = M')
    (h' : L'.gauge (MatUnit.map (Ghost.map f) g) = M')
    (x : L.Jet l) :
    gaugeJet _ _ h' (jetMap _ _ hL x) = jetMap _ _ hM (gaugeJet _ _ h x) := by
  subst L'; subst M'
  obtain ⟨x,rfl⟩ := L.jet_surjective l x
  let y := (⟨_, mem_map f x.property⟩ : (L.map f).sub)
  rw [jetMap_jet rfl x y rfl, gaugeJet_jet, gaugeJet_jet]
  refine (jetMap_jet rfl _ _ ?_).symm
  rw [gaugeEquiv_val, gaugeEquiv_val]
  exact MatUnit.aut_map (Ghost.map f) g x.val

end OAI.NumberTheory.Langlands.LatticeModifications.Lat
