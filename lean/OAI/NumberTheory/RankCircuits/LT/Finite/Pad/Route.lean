module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Bin
public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Bin

@[expose] def Out (s : Finset Nat.Primes) (r : Row) : Prop :=
  ∀ p : s, r ≠ some p.1

lemma extAde (s : Finset Nat.Primes) {x y : Ade K}
    (h : ∀ p : s, x (some p.1) = y (some p.1))
    (h' : ∀ r, Out s r → x r = y r) : x = y := by
  refine Ade.ext fun r => ?_
  by_cases e : ∃ p : s, r = some p.1
  · obtain ⟨p, rfl⟩ := e; exact h p
  · exact h' r (by simpa [Out] using e)

def fill (x : Bin K s) : Ade K :=
  ∑ p : s, Ade.send _ (atRow p x)

lemma fill_some (x : Bin K s) (p : s) : fill x (some p.1) = atRow p x := by
  rw [fill, Ade.sum_apply, Fintype.sum_eq_single p, Ade.send_apply]
  exact fun _ h => Ade.send_apply_of_ne (fun e => h (Subtype.ext (Option.some.inj e.symm))) _

lemma fill_out (x : Bin K s) {r} (h : Out s r) : fill x r = 0 := by
  rw [fill, Ade.sum_apply]
  exact Finset.sum_eq_zero fun p _ => Ade.send_apply_of_ne (h p) _

def send : Bin K s →ₙ+* Ade K where
  toFun := fill
  map_zero' := by simp [fill]
  map_add' x y := by simp [fill, Finset.sum_add_distrib]
  map_mul' x y := extAde s (by simp [fill_some]) (fun r h => by simp [fill_out _ h])

@[simp] lemma send_some (x : Bin K s) (p : s) : send x (some p.1) = atRow p x :=
  fill_some x p

lemma send_out (x : Bin K s) {r} (h : Out s r) : send x r = 0 := fill_out x h

lemma send_rw (x : Bin K s) : send x = ∑ p : s, Ade.send _ (atRow p x) := by rfl

@[fun_prop] lemma continuous_send : Continuous (send (K := K) (s := s)) := by
  change Continuous (fun x : Bin K s => ∑ p : s, Ade.send _ (atRow p x))
  fun_prop

lemma map_send (i : K →+* L) (x : Bin K s) : Ade.map i (send x) = send (map s i x) :=
  extAde s (by simp) (fun _ h => by simp [send_out _ h])

lemma mul_send (x : Ade K) (y : Bin K s) : x * send y = send (read s x * y) :=
  extAde s (by simp) (fun _ h => by simp [send_out _ h])

def post : Bin K s →* Ade K where
  toFun x := send x + 1 - send (1 : Bin K s)
  map_one' := by simp
  map_mul' x y := extAde s (by simp) (fun _ h => by simp only
    [Ade.sub_apply, Ade.add_apply, Ade.mul_apply, send_out _ h, Ade.one_apply]; simp)

lemma post_eq (x : Bin K s) : post x = send x + 1 - send (1 : Bin K s) := by rfl

@[simp] lemma post_some (x : Bin K s) (p : s) : post x (some p.1) = atRow p x := by
  simp [post_eq]

lemma post_out (x : Bin K s) {r} (h : Out s r) : post x r = 1 := by
  simp [post_eq, send_out _ h]

open GL2

def postG : GL2 (Bin K s) →* GL2 (Ade K) :=
  GL.slot send post post_eq

@[fun_prop] lemma continuous_postG : Continuous (postG (K := K) (s := s)) :=
  GL.continuous_slot _ _ post_eq continuous_send
    ((continuous_send.add continuous_const).sub continuous_const)

variable (g : GL2 (Bin K s))

@[simp] lemma postG_a : (postG g).a = post g.a := by rfl
@[simp] lemma postG_b : (postG g).b = send g.b := by rfl
@[simp] lemma postG_c : (postG g).c = send g.c := by rfl
@[simp] lemma postG_d : (postG g).d = post g.d := by rfl

lemma map_post (i : K →+* L) (x : Bin K s) : Ade.map i (post x) = post (map s i x) :=
  extAde s (by simp) (fun _ h => by simp [post_out _ h])

lemma map_postG (i : K →+* L) :
    GL2.map (Ade.map i) (postG g) = postG (GL2.map (map s i) g) := by
  ext : 1 <;> simp [map_send, map_post]

lemma postG_upper (x : Bin K s) : postG (upper x) = upper (send x) := by
  ext : 1 <;> simp

lemma postG_out {r} (h : Out s r) : Ade.getG r (postG g) = 1 := by
  ext : 1 <;> simp [post_out _ h, send_out _ h]

lemma rooted_postG : Rooted (badPlaces K (s : Set Nat.Primes)ᶜ) (postG g) := by
  intro v hv
  have h : Out s v.row := fun p e => hv ⟨p.1, by simp, e⟩
  change v.readG _ = _
  rw [Place.readG_def, postG_out _ h, map_one]

lemma postG_read {g : GL2 (Ade K)} (h : Rooted (badPlaces K (s : Set Nat.Primes)ᶜ) g) :
    postG (GL2.map (read s) g) = g := by
  refine Ade.ext_readG fun v => ?_
  by_cases hv : v ∈ badPlaces K (s : Set Nat.Primes)ᶜ
  · rw [Place.readG_def, Place.readG_def]
    refine congrArg _ ?_
    obtain ⟨p, hp, e⟩ := hv
    let q : s := ⟨p, by simpa using hp⟩
    rw [show v.row = some q.1 from e]
    ext : 1 <;> simp
  · exact (rooted_postG _ v hv).trans (h v hv).symm

end Bin

end Pad

end OAI.NumberTheory.RankCircuits.LT
