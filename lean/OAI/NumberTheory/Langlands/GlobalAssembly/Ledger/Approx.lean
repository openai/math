module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Ledger
import OAI.NumberTheory.Langlands.GlobalDescent

/-!
# Single-level lifting
-/

public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly.Ledger

open Langlands

open Langlands.CFT Langlands.WeilAtlas

variable {F E : GObj} {D W : Type} [Group D] [TopologicalSpace D]
  [Group W] [TopologicalSpace W] {A : Ledger D} {B : Ledger W}

variable {f : High F} {i : Posn E}

theorem turn (g : f.base.Gal) :
    ∃ (E : GObj) (i : Posn E) (b : GArrow E F) (d : Cut f i b) (s : b.base.Gal),
      d.sub s = g ∧ Generates s := by
  obtain ⟨E,i,b,d,eq⟩ := f.fixed (Subgroup.zpowers g)
  obtain ⟨s,rfl⟩ : g ∈ d.sub.range := eq.symm ▸ Subgroup.mem_zpowers g
  refine ⟨_,_,_,d,s,rfl,fun h => ?_⟩
  have := f.fin.gal
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr
    (show d.sub h ∈ Subgroup.zpowers (d.sub s) from eq ▸ (show _ ∈ d.sub.range from ⟨_,rfl⟩))
  exact ⟨n,d.inj (by rw [map_pow]; exact hn)⟩

theorem mem_iff_of_proj {x y} (hi : f.range ≤ i.range)
    (e : A.proj f x = B.proj f y) :
    x ∈ A.over i ↔ y ∈ B.over i := by
  obtain ⟨b,d⟩ := f.exists_cut i hi
  change A.gal x ∈ i.range ↔ B.gal y ∈ i.range
  change f.q (A.gal x) = f.q (B.gal y) at e
  rw [← d.mem_sub,← d.mem_sub,e]

theorem Full.align (ha : A.Full) (hb : B.Full) (hi : f.range ≤ i.range)
    {x y} (hx : x ∈ A.over i)
    (e : A.proj f x = B.proj f y)
    (power : ∀ n : ℕ, x^n ∈ A.over f.toArrow →
      A.mark f.toArrow (x^n) = B.mark f.toArrow (y^n)) :
    A.mark i x = B.mark i y := by
  obtain ⟨L,j,b,d,s,eq,gen⟩ := turn (A.proj f x)
  have xj : x ∈ A.over j := (d.mem_sub _).mp ⟨s,eq⟩
  have yj := (mem_iff_of_proj d.le e).mp xj
  have h : A.mark j x = B.mark j y := by
    apply IdeleClass.map_injective b.base
    rw [← ha.cyclic d x gen eq, ← hb.cyclic d y gen (eq.trans e)]
    apply power
    have := b.fin.gal
    rw [← A.one_iff, map_pow, ← eq, ← map_pow, ← b.card, pow_card_eq_one', map_one]
  have ji : j.range ≤ i.range := by
    obtain ⟨_,c⟩ := f.exists_cut i hi
    intro τ hτ
    obtain ⟨u,hu⟩ := (d.mem_sub _).mpr hτ
    obtain ⟨n,rfl⟩ := gen u
    rw [← c.mem_sub,← hu,map_pow,eq]
    exact pow_mem ((c.mem_sub _).mpr hx) n
  obtain ⟨g,hg⟩ := i.factors _ ji
  rw [ha.coherent (ha.all _) (ha.all _) g hg x xj,
      hb.coherent (hb.all _) (hb.all _) g hg y yj, h]

/-- Requirements at one high level. -/
structure Approx (A : Ledger D) (B : Ledger W) (f : High F) (u : D → W) : Prop where
  proj (x) : B.proj f (u x) = A.proj f x
  power (x) (n : ℕ) : x^n ∈ A.over f.toArrow →
    B.mark f.toArrow (u x ^ n) = A.mark f.toArrow (x^n)
  mul (x y) : B.mark f.toArrow (u x * u y / u (x*y)) = 1

variable {u : D → W} (p : A.Approx B f u)
include p

theorem Approx.mem (hi : f.range ≤ i.range) {x} (hx : x ∈ A.over i) : u x ∈ B.over i :=
  (mem_iff_of_proj hi (p.proj x)).mpr hx

theorem Approx.defect_mem (x y) :
    u x * u y / u (x*y) ∈ B.over f.toArrow := by
  rw [← B.one_iff, map_div, map_mul,p.proj,p.proj,p.proj,map_mul,div_self']

theorem Approx.defect (hb : B.Full) (hi : f.range ≤ i.range) (x y) :
    B.mark i (u x * u y / u (x*y)) = 1 := by
  obtain ⟨g,hg⟩ := i.factors _ hi
  rw [hb.coherent (hb.all _) (hb.all _) g hg _ (p.defect_mem x y),p.mul,map_one]

/-- The key persistence property. -/
theorem Approx.lower [IsTopologicalGroup D] (ha : A.Coherent)
    (r : A.Full ∨ A.Plenty B) (hb : B.Full) (hi : f.range ≤ i.range)
    (wi : A.wants i) (x) (hx : x ∈ A.over i) :
    B.mark i (u x) = A.mark i x := by
  rcases r with h|h
  · exact (h.align hb hi hx (p.proj x).symm (fun n hn => (p.power x n hn).symm)).symm
  have high (y) (hy : y ∈ A.over f.toArrow) :
      B.mark i (u y) = A.mark i y := by
    obtain ⟨g,hg⟩ := i.factors _ hi
    have hp := p.power y 1 (by rwa [pow_one])
    rw [pow_one,pow_one] at hp
    rw [hb.coherent (hb.all _) (hb.all _) g hg _ (p.mem le_rfl hy), ha wi (A.high f) g hg _ hy,hp]
  let H : Subgroup D := {
    carrier := {y | y ∈ A.over i ∧ B.mark i (u y) = A.mark i y}
    one_mem' := ⟨(A.over i).one_mem,high _ (A.over _).one_mem⟩
    mul_mem' := by
      rintro y z ⟨hy,ey⟩ ⟨hz,ez⟩
      have m := (A.over i).mul_mem hy hz
      have hp := p.defect hb hi y z
      rw [B.div ((B.over i).mul_mem (p.mem hi hy) (p.mem hi hz)) (p.mem hi m),
        B.mul (p.mem hi hy) (p.mem hi hz),ey,ez,← A.mul hy hz,div_eq_one] at hp
      exact ⟨m,hp.symm⟩
    inv_mem' := by
      rintro y ⟨hy,ey⟩
      have hz := (A.over i).inv_mem hy
      have hp := p.defect hb hi y y⁻¹
      rw [B.div ((B.over i).mul_mem (p.mem hi hy) (p.mem hi hz))
          (p.mem hi ((A.over i).mul_mem hy hz)),
        B.mul (p.mem hi hy) (p.mem hi hz),ey,mul_inv_cancel,
        high _ (A.over _).one_mem,div_eq_one,← mul_inv_cancel y,A.mul hy hz] at hp
      exact ⟨hz,mul_left_cancel hp⟩ }
  refine (h wi H ?_ ?_ hx).2
  · exact H.isOpen_of_mem_nhds (mem_of_superset ((A.op f.toArrow).mem_nhds
      (A.over _).one_mem) fun y hy => ⟨A.mono hi hy,high y hy⟩)
  · rintro y hy ⟨w,e,m⟩
    have q : B.proj f w = A.proj f y := congrArg f.q e
    have step := m i wi 1 (by rwa [pow_one])
    rw [pow_one,pow_one] at step
    refine ⟨hy,(hb.align hb hi (p.mem hi hy) ((p.proj y).trans q.symm) ?_).trans step.symm⟩
    intro n hn
    rw [← B.one_iff,map_pow,p.proj,← map_pow,A.one_iff] at hn
    exact (p.power y n hn).trans (m _ (A.high f) n hn)

omit p

theorem exists_approx (t : B.Target)
    {G C : Type} [Group G] [CommGroup C] {π : D →* G} {ρ : Act G C}
    (R : Relative π ρ) (g : G →* f.base.Gal) (j : C →* IdeleClass F)
    (he : Equivariant ρ ((classAct f.base).comp g) (.id _) j)
    (hg : Function.Injective g)
    (q : ∀ x, g (π x) = A.proj f x)
    (m : ∀ x, π x = 1 → j (R.ψ x) = A.mark f.toArrow x)
    (c : H2.map _ _ _ _ he R.cls = H2.pull _ g (t.rel f).cls) :
    ∃ u, A.Approx B f u := by
  obtain ⟨u,h⟩ := R.exists_approx (t.rel f) g j he (t.onto_rel f) c
  refine ⟨u,fun x => (h.proj x).trans (q x),?_,h.mul⟩
  intro x n hx
  have hp : π (x^n) = 1 := hg (by rw [map_one,q]; exact (A.one_iff ..).mpr hx)
  have one : B.proj f (u (x^n)) = 1 := by rw [h.proj,hp,map_one]
  have pow := h.pow x n
  rw [(t.rel f).div (by rw [map_pow,h.proj,← map_pow,← map_pow,hp,map_one]) one,
    h.psi _ hp,div_eq_one,m _ hp] at pow
  exact pow

theorem exists_approx_same (r : A.Rich) (t : B.Target)
    (e : (r.rel f).cls = (t.rel f).cls) :
    ∃ u, A.Approx B f u :=
  exists_approx t (r.rel f) (.id _) (.id _) (by intro _ _; rfl) Function.injective_id
    (fun _ => rfl) (fun _ _ => rfl) (by rw [e]; rfl)

end OAI.NumberTheory.Langlands.GlobalAssembly.Ledger
