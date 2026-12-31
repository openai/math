module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Base
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Enlarge

/-!
# The residue windows at zoom

Frobenius and certificate-product by lifting to
positive precision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN


namespace Origin

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B]
    {P : Plain.SetUp B p}
    {A : Sample p 0} {D : Sample p 1}

omit [Basis B] in
lemma fit (e : A ≤ D.residue) {f} (hf : OFit .zoom A f) :
    OFit .zoom D f :=
  hf.mono (by simpa [Sample.residue] using Sample.width_mono e)
    (by simpa [depthBudget] using (log_prime_pos p).le)

lemma lift (e : A ≤ D.residue)
    {m : Model B} {x : Ω → A} (hx : m.Read (A := labOf A) floorQ x) :
    ∃ y, m.Read (A := labOf D) floorQ y ∧
      ∀ i, D.reduce _ (y i) = Sample.incl e (x i) := by
  choose w hw using D.reduce_surj (Nat.zero_le _)
  exact ⟨_, hx.anchor_post (labOf D) (fun x => w (Sample.incl e x)), fun i => hw _⟩

lemma up (s : Plain.Law P .zoom) (e : A ≤ D.residue)
    {f} (hf : OFit .zoom A f)
    {m : Model B} {x : Ω → A} {y : Ω → D}
    (hx : m.Read (A := labOf A) floorQ x)
    (hy : m.Read (A := labOf D) floorQ y)
    (h : ∀ i, D.reduce _ (y i) = Sample.incl e (x i)) :
    m.Read (P.w A f) x ↔ m.Read (P.w D f) y := by
  have k := OFit.incl hf e
  have a := plain_reduce s le_rfl A D.residue (Sample.incl e).toAddMonoidHom
    (fun _ => (Ball.reduce_self ..).symm) hf k
  have b := plain_reduce s (Nat.zero_le 1) D D.residue (D.reduce _).toAddMonoidHom
    (fun _ => rfl) (fit e hf) k
  rw [pulls_iff.mp a, pulls_iff.mp b,read_pull,read_pull,and_iff_right hx,and_iff_right hy]
  exact iff_of_eq (congrArg _ (funext h).symm)

lemma cash (s : Plain.Law P .zoom)
    (c : ∀ D : Sample p 1, Cash (OFit .zoom D) (P.w D)) :
    Cash (OFit .zoom A) (P.w A) := by
  obtain ⟨D,e⟩ := Sample.exists_pre (Nat.zero_le 1) A
  intro _ _ _ _ _ _ C a b d m x y hx hy
  have x₀ := hx.mono ((s.glass A).nonneg a)
  have y₀ := hy.mono ((s.glass A).nonneg b)
  obtain ⟨v,v₀,h⟩ := lift e x₀
  obtain ⟨w,w₀,k⟩ := lift e y₀
  exact (up s e d (floor_post₂ x₀ y₀ (labOf A) (· * ·))
    (floor_post₂ v₀ w₀ (labOf D) (· * ·)) (fun _ => by rw [map_mul,map_mul,h,k])).mpr
    (c D C (fit e a) (fit e b) (fit e d) m
      ((up s e a x₀ v₀ h).mp hx) ((up s e b y₀ w₀ k).mp hy))

def fro {n} (A : Sample p n) [CharP A p] (j) :=
  (iterateFrobenius A p j).toAddMonoidHom

lemma frob (s : Plain.Law P .zoom) {f} (hf : OFit .zoom A f) (j : ℕ)
    (k : ∀ D : Sample p 1, OFit .zoom D f →
      Pulls (P.w D (slide (j * Real.log p) f)) (P.w D f) (fro D j)) :
    Pulls (P.w A (slide (j * Real.log p) f)) (P.w A f) (fro A j) := by
  obtain ⟨D,e⟩ := Sample.exists_pre (Nat.zero_le 1) A
  refine pulls_iff.mpr (eq_by fun m x => ?_)
  rw [read_pull]
  have hg := OFit.frob hf j
  by_cases hx : m.Read (A := labOf A) floorQ x
  · obtain ⟨y,hy,h⟩ := lift e hx
    rw [and_iff_right hx, up s e hg hx hy h,
      pulls_iff.mp (k D (fit e hf)), read_pull,and_iff_right hy]
    exact (up s e hf (hx.anchor_post (labOf A) (fro A j)) (hy.anchor_post (labOf D) (fro D j))
      (fun i => by
        change D.reduce _ (y i ^ _) = Sample.incl e (x i ^ _)
        rw [map_pow,map_pow,h])).symm
  · exact iff_of_false (fun h => hx (h.mono ((s.glass A).nonneg hg))) (fun h => hx h.1)

end Origin
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
