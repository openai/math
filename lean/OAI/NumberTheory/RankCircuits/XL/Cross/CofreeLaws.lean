module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Dual
public import OAI.NumberTheory.RankCircuits.XL.Cross.Reynolds

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

variable {p q : Primes} {t : Primes → ℤ_[p]} {U V : Level}

/-- Globally old at q. No level imposed elsewhere. -/
def old (q : Primes) (s : SymH p t) : Prop :=
  ∃ x y : SymH p t, Sph q x ∧ Sph q y ∧ s = x + Wq q 1 • y

variable [Ihara]

private theorem transfer_fix (d : Diagnostic p t) (r : Fork p q U V)
    {x y : SymH p t} (hx : Sph q x) (hy : Sph q y)
    (e : Fixed V (x + Wq q 1 • y)) (l : Primes) (k : Kq l) (hk : k ∈ U l) :
    hereK l k • x = x ∧ hereK l k • y = y := by
  rcases eq_or_ne l q with rfl|ne
  · exact ⟨hx.eq k,hy.eq k⟩
  have c : Commute (hereK l k) (Wq q 1) := by
    rw [← hereG_kin]
    exact commute_hereG_ne ne ..
  have a : evG q (hereK l k) = 1 := by simp [ne.symm]
  rw [← sub_eq_zero, ← sub_eq_zero (a := _ • y)]
  apply SymH.ihara d q ((hx.shift_of_one a).sub hx) ((hy.shift_of_one a).sub hy)
  rw [smul_sub, sub_add_sub_comm, sub_eq_zero, ← mul_smul, ← c.eq, mul_smul, ← smul_add]
  exact e l k (by rwa [r.away ne])

theorem transfer_layer (d : Diagnostic p t) (r : Fork p q U V)
    {x y : SymH p t} (hx : Sph q x) (hy : Sph q y)
    {m : ℕ} (h : x + Wq q 1 • y ∈ layer V m) :
    x ∈ layer U m ∧ y ∈ layer U m := by
  obtain ⟨e,w⟩ := mem_layer.mp h
  rw [smul_add, smul_comm _ (Wq q 1)] at w
  obtain ⟨a,b⟩ := SymH.ihara d q (hx.smul _) (hy.smul _) w
  exact ⟨mem_layer.mpr ⟨fun l k hk => (transfer_fix d r hx hy e l k hk).1, a⟩,
    mem_layer.mpr ⟨fun l k hk => (transfer_fix d r hx hy e l k hk).2, b⟩⟩

namespace Columns

variable [Width] (C : Columns p t)

theorem dual_old (d : Diagnostic p t) (r : Fork p q U V) (m : ℕ) (f) :
    old q (C.dual r.hv m f) ↔ ∀ z ∈ layer V m, New q 1 z → f z = 0 := by
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    have hh : x + Wq q 1 • y ∈ layer V m := by
      rw [← e, mem_layer]
      exact ⟨C.fixed_dual _ _ _, C.torsion_dual ..⟩
    obtain ⟨hx',hy'⟩ := transfer_layer d r hx hy hh
    obtain ⟨g,rfl⟩ := C.dual_onto r.hu m hx'
    obtain ⟨h,rfl⟩ := C.dual_onto r.hu m hy'
    intro z hz n
    rw [(C.dual_equation m r f g h).mp e z hz, trR_apply, trL_apply, trL_apply,
      n.left, n.right, map_zero, map_zero, zero_add]
  · intro hf
    obtain ⟨w,hw⟩ := Divs.extend p ((both q).domRestrict (layer V m))
      (f.domRestrict _) (fun z e => hf z.val z.property
        ((r.new_iff (mem_layer.mp z.property).1).mpr e))
    obtain ⟨g,h,e⟩ := split_test w
    refine ⟨_,_, (C.fixed_dual r.hu m g).sph r.top, (C.fixed_dual r.hu m h).sph r.top,
      (C.dual_equation m r f g h).mpr ?_⟩
    intro z hz
    rw [← e]
    exact (hw ⟨z,hz⟩).symm

include C

theorem lift_new (d : Diagnostic p t) (ne : q ≠ p)
    (hu : TameLevel p U) (hv : TameLevel p V) (le : V ≤ U)
    (u : U q = flag q 1) (v : V q = flag q 1)
    {ι : Type} [Fintype ι] {g : ι → GA} (r : Reps U.ga V.ga g)
    (m : ℕ) {x : SymH p t} (hx : x ∈ layer U m) (n : New q 1 x) :
    ∃ y ∈ layer V m, New q 1 y ∧ trSum g y = x := by
  have : x ∈ (layer V m ⊓ newSpace ℤ_[p] (SymH p t) q 1).map (trSum g) := by
    apply Divs.mem p
    intro f hf
    have h := (C.dual_old d (fork_at_bottom ne hv v) m (f.comp (trSum g))).mpr
      (fun z hz nz => hf _ ⟨z,⟨hz,nz⟩,rfl⟩)
    rw [C.dual_trSum hu m hv le r] at h
    exact (C.dual_old d (fork_at_bottom ne hu u) m f).mp h x hx n
  obtain ⟨y,⟨hy,ny⟩,e⟩ := this
  exact ⟨y,hy,ny,e⟩

theorem divisible_new (d : Diagnostic p t) (r : Fork p q U V) (m : ℕ)
    {x : SymH p t} (hx : Fixed V x) (n : New q 1 x) :
    ∃ y, Fixed V y ∧ New q 1 y ∧ (p.val ^ m : ℕ) • y = x := by
  obtain ⟨y,hy,e⟩ := C.divisible r.hv m hx
  have hL : trL q y ∈ layer U m := mem_layer.mpr
    ⟨r.fixed_trL hy, by rw [← map_nsmul, e]; exact n.left⟩
  have hR : trR q y ∈ layer U m := mem_layer.mpr
    ⟨r.fixed_trR hy, by rw [← map_nsmul, e]; exact n.right⟩
  obtain ⟨z,hz,ez⟩ := C.pair_onto m d r hL hR
  obtain ⟨fz,bz⟩ := mem_layer.mp hz
  refine ⟨y-z, hy.sub fz, (r.new_iff (hy.sub fz)).mpr ?_,
    by rw [smul_sub, e, bz, sub_zero]⟩
  rw [map_sub, ez, both_apply, sub_self]

theorem cofree_laws (d : Diagnostic p t) : CofreeLaws p t where
  divisible hu m _ := C.divisible hu m
  reynolds hu hv le norm _ _ _ r := C.reynolds hu hv le norm r
  trace_pair ne _ hu u m _ _ hx hy ex ey := by
    obtain ⟨z,hz,e⟩ := C.pair_onto m d (fork_at_top ne hu u)
      (mem_layer.mpr ⟨hx,ex⟩) (mem_layer.mpr ⟨hy,ey⟩)
    rw [mem_layer] at hz
    rw [both_apply, Prod.mk.injEq] at e
    exact ⟨z,hz.1,hz.2,e⟩
  divisible_new ne _ hv v m _ hx n := C.divisible_new d (fork_at_bottom ne hv v) m hx n
  trace_new ne _ _ hu hv le _ u v _ _ _ r m _ hx n ex := by
    obtain ⟨y,hy,ny,e⟩ := C.lift_new d ne hu hv le u v r.ig_map m (mem_layer.mpr ⟨hx,ex⟩) n
    rw [trSum_apply] at e
    rw [mem_layer] at hy
    exact ⟨y,hy.1,ny,hy.2,e⟩

end Columns

end OAI.NumberTheory.RankCircuits.XL.Cross
