module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Sonar
public import OAI.NumberTheory.RankCircuits.XL.Auto.GermAPI
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Sparks
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Spec

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL North Gal Auto Filter Module
open scoped Topology

namespace Tympanum

open Sys Analytic

variable {p : Primes} {t : Primes → ℤ_[p]}

abbrev move (t : Primes → ℤ_[p]) : GQ →* End ℤ_[p] (SymH p t) :=
  SymH.transport p t Loop GQ

abbrev bridge (t : Primes → ℤ_[p]) : SymH p t →ₗ[ℤ_[p]] Sect (V p) :=
  SymH.bridge p t Loop

lemma shift (g : GQ) (k : GA) (x : SymH p t) :
    move t g (k • x) = k • move t g x := SymH.transport_shift ..

def drum (t : Primes → ℤ_[p]) : GQ → End ℤ_[p] (SymH p t) :=
  pulse (move t) (chi p)

lemma sound (g) (x : SymH p t) :
    drum t g x = move t g x + chi p g • move t g⁻¹ x := pulse_apply ..

structure Ready (t : Primes → ℤ_[p]) : Prop where
  odd : Odd p.val
  diag : Diagnostic p t

namespace Ready

variable (r : Ready t)
include r

lemma divide [Cofree] {q} (h : q ≠ p) {x : SymH p t} (hx : Sph q x)
    {n : ℕ} (hn : n ≠ 0) : ∃ y : SymH p t, Sph q y ∧ n • y = x := by
  obtain ⟨L,c,f⟩ := some_calm p x.centered
  have c' : Calm p (L.set q ⊤) := c.set h isOpen_univ le_top
  have spill : Spills (fixedSpace ℤ_[p] (SymH p t) (L.set q ⊤)) :=
    fun _ hz => by simpa only [pow_one] using!
      (Cofree.laws r.odd r.diag).divisible c'.tame 1 hz
  obtain ⟨y,fy,e⟩ := spill.by_nat hn (f.set hx)
  exact ⟨y,Fixed.sph fy (by simp),e⟩

variable [Germs] [Sparks]

lemma bridged : SymH.IsBridge p t Loop (bridge t) :=
  Germs.bridge r.diag (Sparks.law p)

lemma moves (g) (x : SymH p t) :
    bridge t (move t g x) = g • bridge t x :=
  SymH.bridge_transport r.bridged g x

lemma move_local (x : SymH p t) (g : GQ) :
    ∀ᶠ f in 𝓝 g, move t f x = move t g x := by
  have lim : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_id.tendsto g).const_mul g⁻¹
  filter_upwards [lim.eventually (sect_smooth (bridge t x))] with h hh
  exact r.bridged.injective (by
    rw [r.moves,r.moves, ← inv_smul_eq_iff, ← mul_smul]; exact hh)

lemma smooth [Width] (x : SymH p t) (g : GQ) :
    ∀ᶠ f in 𝓝 g, drum t f x = drum t g x := by
  have hx : Floats p (move t g⁻¹ x) := SymH.torsion _
  filter_upwards [r.move_local x g,
      (continuous_inv.tendsto g).eventually (r.move_local x g⁻¹),
      ((chi_continuous p).tendsto g).eventually (hx.smooth _)] with f h k e
  rw [sound,sound,h,k,e]

variable [Cofree] [Fiber.Spec]

lemma es {q} (h : q ≠ p) {x : SymH p t} (hx : Sph q x) :
    drum t (Fr q) x = Hec q x := by
  obtain ⟨n,c⟩ := Fiber.Spec.holds p q h.symm
  obtain ⟨y,hy,rfl⟩ := r.divide h hx c.pos.ne'
  rw [map_nsmul, Hec_smul, sound, chi_Fr h, Nat.cast_smul_eq_nsmul]
  have e := c.es _ (hy.map (bridge t) r.bridged.shift)
  change _ • (_ - (Fr q • _ + _ • _ • (Fr q)⁻¹ • _)) = _ at e
  rw [← r.moves, ← r.moves, ← r.bridged.shift,
      SymH.centered _ _ (Zq_mem_center q), smul_sub] at e
  refine r.bridged.injective ?_
  rw [map_nsmul,map_add,map_nsmul,map_nsmul,map_Hec _ _ r.bridged.shift]
  exact (sub_eq_zero.mp e).symm

lemma conj {q} (h : q ≠ p) (s : GQ) {x : SymH p t} (hx : Sph q x) :
    drum t (conjFr q s) x = Hec q x := by
  have eq := congrArg (move t s) (r.es h (hx.map _ (shift s⁻¹)))
  rw [map_Hec _ _ (shift s),← End.mul_apply (move t s) (move t s⁻¹),
    ← map_mul,mul_inv_cancel,map_one,End.one_apply] at eq
  rw [← eq,sound,sound,conj_kill,conjFr]
  simp only [mul_inv_rev, inv_inv, map_mul, End.mul_apply, map_add, map_smul]

variable [Chebot] [Width]

lemma ringing : Ringing (move t) (chi p) := by
  intro g f
  refine LinearMap.ext fun x => ?_
  change drum t g (move t f x) = move t f (drum t g x)
  obtain ⟨q,s,⟨e,d⟩,hx,ne⟩ := choose_conjFr g
    ((r.smooth x g).and (r.smooth (move t f x) g))
    ((eventually_sph x).and (eventually_cofinite_ne p))
  rw [← e, ← d,r.conj ne s hx,r.conj ne s (hx.map _ (shift f)),map_Hec _ _ (shift f)]

lemma law (g h : GQ) (x : SymH p t) :
    drum t g (drum t h x) = drum t (g*h) x + chi p h • drum t (g*h⁻¹) x :=
  DFunLike.congr_fun (r.ringing.mul g h) x

end Ready
end Tympanum

end OAI.NumberTheory.RankCircuits.LT.Outer
