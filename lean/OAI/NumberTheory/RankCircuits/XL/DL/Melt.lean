module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Case
public import OAI.NumberTheory.RankCircuits.XL.Sys.Tide

/-!
# Melting local constraints into characteristic zero
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys North Fiber


variable {p q : Primes} {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]
    [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X]

/-- The local geometry hypotheses used in the characteristic-zero
arguments, for the underlying discrete module. -/
structure Snow (q : Primes) (X : Type) [AddCommGroup X] [DistribMulAction GA X]
    [DistribMulAction GQ X] : Prop where
  tests : ∃ b, Case q X b
  alt (x : X) : Inert q x → x ∈ Alt q X

variable {x : Tide p X}

namespace Snow

section Eval
omit [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X]

theorem stable {U} (h : Stable q U x) (z) : Stable q U (x z) :=
  fun _ e => DFunLike.congr_fun (h _ e) z

theorem batch (b : Batch q) (x : Tide p X) (z) :
    b.act x z = b.act (x z) := by simp [Batch.act_eq]

theorem up_sample (x : Tide p X) (z) : Up q x z = Up q (x z) := batch _ _ _
theorem hec_sample (x : Tide p X) (z) : Hec q x z = Hec q (x z) := batch _ _ _


theorem new_sample {n} (h : New q n x) (z) : New q n (x z) := by
  refine ⟨stable h.stable z, ?_, ?_⟩
  · simpa [Lower,batch] using DFunLike.congr_fun h.left z
  · simpa [Lower,batch] using DFunLike.congr_fun h.right z

end Eval

omit [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]
    [DistribMulAction GQ X] [SMulCommClass GQ ℤ_[p] X] in
private theorem thaw {b : ℕ} (pos : 0 < b) (hx : ∀ z, b • x z = 0) : x = 0 := by
  have nz : (b : QL p) ≠ 0 := by exact_mod_cast pos.ne'
  exact (smul_eq_zero.mp (show (b : QL p) • x = 0 by
    rw [Nat.cast_smul_eq_nsmul]; exact Wave.ext hx)).resolve_left nz

variable (s : Snow q X)
include s

omit [SMulCommClass GA ℤ_[p] X] in
theorem alt_sample (h : Inert q x) (z) : x z ∈ Alt q X :=
  s.alt _ (fun _ e => DFunLike.congr_fun (h _ e) z)

theorem unram {t} (ht : t ∈ inertia q) (h : Stable q GL2.det.ker x) :
    hereK q (mirror q t) • loc q t • x = x := by
  obtain ⟨_,c⟩ := s.tests
  exact sub_eq_zero.mp (thaw c.pos fun z => c.unram _ ht _ (stable h z))


theorem sph_inert (h : Sph q x) : Inert q x := by
  intro t ht
  apply (MulAction.injective (hereK q (mirror q t)))
  dsimp only
  rw [s.unram ht (h.mono le_top),h.eq]

theorem es (h : Sph q x) :
    Hec q x = loc q (frob q) • x + q.val • Zq q • (loc q (frob q))⁻¹ • x := by
  obtain ⟨_,c⟩ := s.tests
  refine sub_eq_zero.mp (thaw c.pos (fun z => ?_))
  rw [Wave.sub_apply,hec_sample]
  exact c.es _ (stable h z)

theorem wild {t} (ht : t ∈ North.wild q) (h : Stable q (ball q 1) x) :
    spill q t (spill q t x) = 0 := by
  obtain ⟨_,c⟩ := s.tests
  exact Wave.ext fun z => c.wild _ ht _ (stable h z)

theorem high {n} (hn : 2 ≤ n) (h : Inert q x) (u : New q n x) : x = 0 := by
  obtain ⟨_,c⟩ := s.tests
  exact thaw c.pos fun z => c.high n hn _ (s.alt_sample h z) (new_sample u z)

theorem quadratic (h : Inert q x) (u : New q 1 x) :
    let y := loc q (frob q) • x - Up q x
    loc q (frob q) • y = q.val • Up q y := by
  obtain ⟨_,c⟩ := s.tests
  dsimp only
  refine sub_eq_zero.mp (thaw c.pos (fun z => ?_))
  simp only [Wave.sub_apply,Wave.gq_apply,Wave.nsmul_apply,up_sample]
  exact c.quadratic _ (s.alt_sample h z) (new_sample u z)


omit s in
private theorem echo (t : Kq q) (n) (x : Tide p X) (z) :
    echoTame q t n x z = echoTame q t n (x z) := by
  simp [echoTame]

theorem dl : ∃ t : Kq q, orderOf (GL2.map PadicInt.toZMod t) = q.val ^ 2 - 1 ∧
    ∀ x : Tide p X, Stable q (ball q 1) x →
      (∀ k, downstream q (hereK q k • x) = 0) →
      echoTame q t (q.val + 1) x = 0 := by
  obtain ⟨_,c⟩ := s.tests
  obtain ⟨t,order,h⟩ := c.dl
  refine ⟨t,order,fun x hx a => thaw c.pos (fun z => ?_)⟩
  rw [echo]
  exact h _ (stable hx z) fun k => by
    simpa [downstream,echo,swell] using DFunLike.congr_fun (a k) z

end Snow
end OAI.NumberTheory.RankCircuits.XL.DL
