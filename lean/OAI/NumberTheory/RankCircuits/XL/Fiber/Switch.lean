module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Deform
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Branch

/-!
# Switching vertical residues

If the branches are smooth, Kummer-Cartier classes on the model allow
arbitrary "switching" by vertical component. We prove a version for
actual function representatives normalized to have vertical order
zero. This is for use with trace, on the way to a level-lowering
argument.

The construction is to use sections A,B peaking on complementary
components, combine as f A^n + B^n, and apply our Kummer deformation
lemma.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk


namespace Fabric

variable {F : Type*} [Field F] {P V : Type*}
variable {T : Fabric F P V} {f D a b : F} {n d : ℕ}

lemma Bark.field (h : T.Bark n f) : f ∈ T.K ∧ f ≠ 0 := by
  silk [h.vu T.existsV.some,T.wle T.existsV.some]

lemma Bark.unscale (h : T.Bark n f) (u : ∀ v, UnitAt (T.W v) D) :
    T.Bark n (f / D^n) where
  vu v := by silk [T.vertical v,h.vu v,u v]
  cartier x := by
    have uu := u T.existsV.some
    obtain ⟨b,hb,k⟩ := h.cartier x
    refine ⟨D*b,by silk [T.safe,T.wle T.existsV.some], ?_⟩
    rwa [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ uu.ne)]

private lemma tint (sm : T.Smooth) (tame : T.Tame n) {x v u}
    (inc : T.R x ≤ T.W v) (hu : UnitAt (T.R x) u)
    (ha : a ∈ T.R x) (na : UnitAt (T.W v) a) :
    ∃ u' c, UnitAt (T.R x) u' ∧ UnitAt (T.R x) c ∧
      u - u' ∈ T.W v * ⌜T.z⌝ ∧ u' - c^n ∈ T.R x * ⌜a⌝ := by
  have site := T.site x; have meter := T.meter v
  obtain ⟨b,hb,h⟩ := tame.roots x hu
  obtain ⟨k,s⟩ := (sm x v inc).grade (T.point x) (T.shut x) (by silk) ha (by silk)
  let z := u-b^n
  have p := tame.pos
  obtain ⟨c,cb,e⟩ := hensel_unit (T.point x) (tame.region x)
    (y := b) (by silk) (z := z) h (f := u) (by silk) k
  have ec : u-c^n ∈ T.R x ⊓ (T.W v * ⌜T.z⌝) + T.R x * ⌜a⌝ := by silk
  obtain ⟨d,hd,g,hg,q⟩ := Span.mem_add.mp ec
  refine ⟨u-d,c, ?_,by silk,by silk,?_⟩
  · silk [d⁻¹]
  · rw [sub_right_comm, ← q, add_sub_cancel_left]; exact hg

private lemma combine (sm : T.Smooth) (tame : T.Tame n) {x v u g}
    (hu : UnitAt (T.R x) u) (hg : g ∈ T.R x)
    (eq : a = u*g^n)
    (hb : b ∈ T.R x)
    (na : UnitAt (T.W v) a) (nb : b ∈ T.W v * ⌜T.z⌝)
    (off : ∀ w, w ≠ v → a ∈ T.W w * ⌜T.z⌝) :
    ∃ U, UnitAt (T.R x) U ∧ ∃ G ∈ T.R x,
      a+b^n - U*G^n ∈ T.R x * ⌜T.z⌝ := by
  have site := T.site x; have pos := tame.pos
  obtain ⟨U,c,hU,hc,on,h⟩ : ∃ U c, UnitAt (T.R x) U ∧ UnitAt (T.R x) c ∧
      (T.R x ≤ T.W v → u-U ∈ T.W v * ⌜T.z⌝) ∧ U-c^n ∈ T.R x * ⌜a⌝ := by
    by_cases inc : T.R x ≤ T.W v
    · obtain ⟨_,_,r,s,t,e⟩ := tint sm tame inc hu (by silk) na
      exact ⟨_,_,r,s,fun _ => t,e⟩
    · exact ⟨1,1,by silk,by silk,fun h => (inc h).elim,by simp⟩
  let G := g+b/c
  refine ⟨U,hU,G,by silk,?_⟩
  rw [← pow_one T.z]
  refine T.detect _ (by silk) (fun w inc => ?_)
  rw [pow_one]
  have meter := T.meter w
  by_cases nw : w = v
  · subst w
    have : G-g = b/c := add_sub_cancel_left ..
    silk! [on inc,u*g^n - U*G^n]
  · have ec : c^n * (b/c)^n = b^n := by
      rw [← mul_pow,mul_div_cancel₀ _ hc.ne]
    have : G-b/c = g := add_sub_cancel_right ..
    silk! [off w nw,c^n*(b/c)^n - U*G^n]

lemma canvas (ha : a ∈ T.L d) (h : f*a ∈ T.L d) (hn : 0 < n) :
    f*a^n ∈ T.L (d*n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ', ← mul_assoc]
  silk [T.powers d (k+1)]

private lemma blocks (h : T.Bark n f) (v : V) :
    ∃ d a b, a ∈ T.L d ∧ b ∈ T.L d ∧ f*a ∈ T.L d ∧
      UnitAt (T.W v) a ∧ b ∈ T.W v * ⌜T.z⌝ ∧
      ∀ w, w ≠ v → a ∈ T.W w * ⌜T.z⌝ ∧ UnitAt (T.W w) b := by
  classical
  obtain ⟨g,k⟩ := T.weak (fun w => if w = v then 1 else 0)
    (fun w => by split <;> silk [T.vertical w])
  have hg (w) : g ∈ T.W w := by
    specialize k w
    split at k <;> silk [T.vertical w]
  obtain ⟨d,c,hc,uc,cg⟩ := T.clear hg
  obtain ⟨e,t,ht,ut,tf⟩ := T.clear (fun w => (h.vu w).mem)
  have p := T.product d e
  have kv := k v; rw [ite_eq_left rfl] at kv
  have vertical := T.vertical v
  refine ⟨d+e,c*g*t,(c-c*g)*t,by silk,by silk,by silk,
    by silk [uc v,ut v], ?_, fun w nw => ?_⟩
  · silk! [uc v,ut v,mul_one c,c*1-c*g]
  · have kw := k w; rw [ite_eq_right nw] at kw
    silk [uc w,ut w,T.vertical w]

lemma ratio_mem (hn : 0 < n) {x c} (ha : a ∈ T.K) (hc : c ∈ T.K)
    (u : UnitAt (T.R x) (f*c^n)) (h : f*a^n ∈ T.R x) :
    a/c ∈ T.R x := by
  refine T.rroot x (by silk [T.safe]) hn ?_
  silk [div_pow a c n,T.point x]

theorem switch (sm : T.Smooth) (tame : T.Tame n) (h : T.Bark n f) (v : V) :
    ∃ g, T.Bark n g ∧
      g - f ∈ T.W v * ⌜T.z⌝ ∧
      ∀ w, w ≠ v → g - 1 ∈ T.W w * ⌜T.z⌝ := by
  obtain ⟨d,a,b,ha,hb,hfa,na,nb,off⟩ := blocks h v
  have pos := tame.pos
  have hA := canvas ha hfa pos
  let f' := f*a^n+b^n
  have hf' : f' ∈ T.L (d*n) := by silk [T.powers d n]
  have hv := T.vertical v
  have uf' (w) : UnitAt (T.W w) f' := by
    by_cases n : w=v
    · subst w; silk [h.vu v]
    · silk [off w n,h.vu w,T.vertical w]
  obtain ⟨F',bark,close⟩ := T.deform tame hf' uf' (fun x => by
    have site := T.site x
    obtain ⟨c,hc,u⟩ := h.cartier x
    have r := (T.mem.mp hA).2 x
    dsimp [f']
    rw [add_mul,pow_mul,mul_assoc, ← mul_pow, ← mul_pow]
    rw [pow_mul,mul_assoc, ← mul_pow] at r
    refine combine sm tame (v := v) u (ratio_mem pos (by silk [T.lk d]) hc u r)
      ?_ ((T.mem.mp hb).2 x) ?_ ?_ (fun w nw => ?_)
    · rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by silk)]
    · silk [h.vu v,T.tw x d v]
    · silk [T.tw x d v]
    · silk [h.vu w,T.tw x d w,off w nw,T.vertical w])
  have u (w) : UnitAt (T.W w) (a+b) := by
    by_cases n : w=v
    · subst w; silk
    · silk [off w n,T.vertical w]
  refine ⟨_, bark.unscale u, ?_, fun w nw => ?_⟩
  · rw [div_sub' (by silk [u v]), mul_comm _ f]
    silk! [u v,h.vu v,close v,f*a^n-f*(a+b)^n, add_sub_cancel_left a b]
  · rw [div_sub' (by silk [u w]), mul_one]
    silk! [off w nw,T.vertical w,u w,h.vu w,close w,b^n-(a+b)^n, add_sub_cancel_right a b]

end Fabric
end OAI.NumberTheory.RankCircuits.XL.Fiber
