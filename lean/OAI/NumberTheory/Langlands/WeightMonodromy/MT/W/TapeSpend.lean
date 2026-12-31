module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Hub.Tape

/-!
# Paying valuation on tapes

Raw shifted-list transport for scalar spending; cool both sides.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Filter Analysis.Langlands.Square
open scoped Classical

/-- Readings are functorial along f. -/
def Sends {B : Bank} {X Y : AL} (P : Em B.geo X) (Q : Em B.geo Y) (f : X → Y) : Prop :=
  ∀ (m : Model B) {x}, m.Read P x → m.Read Q (fun i => f (x i))

variable {B : Bank} [Basis B] {p : ℕ} [Fact p.Prime]

lemma Sends.loosen {X Y} {P : Em B.geo X} {Q : Em B.geo Y} {f} (h : Sends P Q f) (t) :
    Sends (loosen t P) (loosen t Q) f :=
  fun _ => looser_one f h

def Row.pay {d : ℝ} (hd : 0 ≤ d) (r : Row) : Row :=
  ⟨r.k,_,r.beam.sub hd⟩

def Sheetlet.pay {d : ℝ} (hd : 0 ≤ d) (s : Sheetlet) : Sheetlet :=
  s.map (Row.pay hd) (fun _ => id)

omit [Fact p.Prime] in
lemma peak_pay (p) {d : ℝ} (hd : 0 ≤ d) (s : Sheetlet) :
    peak p (s.pay hd) = fade d (peak p s) :=
  peak_cool p s (Row.pay hd) _ (rate d) (rate_nonneg hd) fun _ => sub_add_eq_add_sub ..

variable {l : ℕ} {A : Node p}

def token (l) (a : A.s) := times (Stack.teich p l a)

namespace Hub
variable {H : Hub B p} {R : ℝ} {s : Sheetlet}

lemma Uses.sends (u : Uses H A R s) {Y} {Q : Em B.geo Y}
    (f : Stack p l A.s →+ Y)
    (h : ∀ r ∈ s.rows, Sends (H.query A l R r.f) Q (f ∘ biller A l r.k)) :
    Sends (H.raw A l R s) Q f := by
  intro m x hx
  refine u.reason hx (fun y => m.Read Q (fun j => f (y j))) (fun _ k _ => h _ k m) ?_
  intro _ _ i j
  simp only [Pi.add_apply,map_add]; exact i.add j

lemma tape_spend (H : Hub B p) (l) (hr : 0 < R) {f} (hf : Tent f) {d : ℝ} (hd : 0 ≤ d) :
    ∀ᶠ A in big p, ∀ a, Val A a d → Sends (H.tape l R (fade (d*Real.log p) f) A)
      (H.tape l R f A) (token l a) := by
  have n := mul_nonneg hd (logp p).le
  obtain ⟨s,rfl⟩ := hf.encode p
  obtain ⟨t,h,k⟩ := (((H.good l hr hf).plays s rfl).and
    ((H.good l hr (hf.fade n)).plays _ (peak_pay p n s))).exists
  filter_upwards [h,k,H.ev_uses hr (s.heat t),H.ev_uses hr ((s.pay n).heat t)] with A i j u v a ha
  rw [i,j]
  apply Sends.loosen
  apply v.sends
  intro r k m x hx
  have b := v.valid r k
  obtain ⟨_,k1,rfl⟩ := Finset.mem_image.mp k
  obtain ⟨z,k2,rfl⟩ := Finset.mem_image.mp k1
  have w : z.heat t ∈ (s.heat t).rows := Finset.mem_image_of_mem _ k2
  have y := u.speak w (b.spend (u.valid _ w) ha ?_ hx)
  · refine (congrArg (m.Read _) (funext fun i => ?_)).mp y
    exact mul_left_comm _ _ (x i)
  · intro i
    simp only [Row.pay,Row.heat,sub_add_eq_add_sub]
    exact .rfl

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

