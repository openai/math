module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Cuts
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Reach

/-!
# More on cuts

An affine patching lemma for additive congruences.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk


variable {F : Type*} [Field F] {V : Set (AbsoluteValue F ℝ)} {R K : Span F}
variable (c : Cuts V K R)
include c

lemma stiff {x y : F} (nx : x ≠ 0) (hx : x ∈ R) (hy : y ∈ R)
    (disjoint : ∀ v ∈ V, v x = 1 ∨ v y = 1) :
    Stiff R x y where
  fst := hx
  snd := hy
  cancel a ha h := by
    have : a / x ∈ R := c.mem.mpr ⟨by silk [c.safe,c.le], fun v hv => by
      obtain ⟨b,hb,e⟩ := mem_mul_atom.mp h
      mist only [congrArg v e,disjoint v hv,c.bound hv ha,c.bound hv hb]⟩
    silk

lemma affine_patch {u b : F} (hu : u ∈ K) (nu : u ≠ 0)
    (target : AbsoluteValue F ℝ → F → Prop)
    (hb : b ∈ K)
    (bound : ∀ v ∈ V, ∀ a, target v a → v a ≤ v b)
    (patches : ∀ m, MaxAt R m → ∃ f ∈ K,
      ∀ v ∈ incident V (surround R m), ∀ a, target v a → v (f-a) ≤ v u) :
    ∃ f ∈ K, ∀ v ∈ V, ∀ a, target v a → v (f-a) ≤ v u := by
  let ok (s f : F) := ∀ v ∈ V, ∀ a, target v a → v (f-s*a) ≤ v u
  have safe := c.safe
  have le := c.le
  have box := c.box
  let I := Span.ofPred (fun s => s ∈ R ∧ ∃ f ∈ K, ok s f)
    ⟨zero_mem _,0,zero_mem _,fun _ _ _ _ => by rw [zero_mul,sub_zero]; mist only⟩ (by
      rintro x y ⟨hx,f,hf,h⟩ ⟨hy,g,hg,k⟩
      refine ⟨sub_mem hx hy,f-g,sub_mem hf hg,fun v hv a ha => ?_⟩
      have : Mist.Ultra v := ⟨c.ultra v hv⟩
      rw [sub_mul, sub_sub_sub_comm]
      mist only [h v hv a ha,k v hv a ha])
  have mi (s) : s ∈ I ↔ s ∈ R ∧ ∃ f ∈ K, ok s f := Span.mem_ofPred
  have i : Pocket R I := by
    refine ⟨Span.mul_le.mpr ?_,fun _ h => ((mi _).mp h).1⟩
    intro r s hr hs
    obtain ⟨hs,f,hf,h⟩ := (mi _).mp hs
    refine (mi _).mpr ⟨box.mul_mem hr hs,r*f,by silk,fun v hv a ha => ?_⟩
    rw [mul_assoc, ← mul_sub]
    mist only [c.bound hv hr,h v hv a ha]
  suffices 1 ≤ I by
    obtain ⟨_,f,hf,h⟩ := (mi _).mp (Span.one_le.mp this)
    exact ⟨f,hf,by simpa only [ok,one_mul] using h⟩
  by_contra n
  obtain ⟨m,hm,le⟩ := box.maxAt i n
  obtain ⟨f,hf,k⟩ := patches m hm
  have den := hm.prime.surround
  obtain ⟨s,hs,sf⟩ := c.clear den (x := f/u) (by silk)
  obtain ⟨t,ht,tb⟩ := c.clear den (x := b/u) (by silk)
  obtain ⟨r,off⟩ := den.mul hs ht
  refine off (le ((mi _).mpr ⟨r,s*t*f,by silk [c.le],fun v hv a ha => ?_⟩))
  by_cases inc : v ∈ incident V (surround R m)
  · rw [← mul_sub]; mist only [k v inc a ha,c.bound hv r]
  · have : Mist.Ultra v := ⟨c.ultra v hv⟩
    mist only [nu,sf v hv inc,tb v hv inc,bound v hv a ha,
      c.bound hv hs.1,c.bound hv ht.1]

end OAI.NumberTheory.RankCircuits.XL.Fiber
