module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Vertex
public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift
import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil

@[expose] public section
noncomputable section

/-!
# Relay actors

Special-fiber full actor, but allowing initial and final gauges to vary
independently. It sends `x` to `y` through level `l` if all squares commute
at that level.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile
open AG
open Step.Edge (src dst)

variable {p n : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {E : Type}
  {P : Profile n E} {l m k : ℕ∞}

abbrev Baton (P : Profile n E) (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :=
  P.Actors (fun _ => (p : WittVector p A))

namespace Baton

abbrev GaugeW (p : ℕ) [Fact p.Prime] (n : ℕ) (E A : Type) [CommRing A] :=
  Gauge n E (WittVector p A)

def atV (a : P.Baton p A) (g : GaugeW p n E A) : P.Vertex → GaugeW p n E A :=
  Fin.cases g fun i => dst (a.edge (.inl i))

def atPanel (a : P.Baton p A) (g : GaugeW p n E A) :
    (i : P.Panel) → GaugeW p (P.size i) (P.Factors i) A
  | .inl i => a.atV g i.castSucc
  | .inr _ => 1

def received (a : P.Baton p A) (g : GaugeW p n E A) :
    P.VertexData (WittVector p A) :=
  (a.atPanel g,a.atV g (Fin.last _))

abbrev jetV (l : ℕ∞) :
    P.VertexData (WittVector p A) →* P.VertexData (JetRing p l A) :=
  VertexData.map JetRing.of

def Sends (l : ℕ∞) (x y : P.VertexData (WittVector p A)) (g : GaugeW p n E A)
    (a : P.Baton p A) : Prop :=
  jetV l (a.received g * x) = jetV l (y * Actors.outgoing a)

def jet (l : ℕ∞) : P.Baton p A →* P.Actors (fun _ => (p : JetRing p l A)) :=
  Actors.map JetRing.of (fun _ => map_natCast ..)

lemma received_mul (a b : P.Baton p A) (g h : GaugeW p n E A) :
    (a*b).received (g*h) = a.received g * b.received h := by
  have t (i) : (a*b).atV (g*h) i = a.atV g i * b.atV h i := by
    cases i using Fin.cases <;> rfl
  refine VertexData.ext ?_ (t (Fin.last _))
  rintro (i|i)
  · exact t i.castSucc
  · exact (one_mul _).symm

lemma received_one : received (1 : P.Baton p A) 1 = 1 := by
  have := received_mul (1 : P.Baton p A) 1 1 1
  simpa using this.symm

lemma received_eq (a : P.Baton p A) (g) (b : P.Baton p A) (he : a.edge = b.edge)
    (F : GaugeW p n E A →* GaugeW p n E A) (hf : F b.close = g) :
    a.received g = Actors.incoming F b := by
  have t (i) : a.atV g i = Actors.left F i b := by
    cases i using Fin.cases
    · exact hf.symm
    · exact congrArg dst (congrFun he _)
  refine VertexData.ext ?_ (t (Fin.last _))
  rintro (i|i)
  · exact t i.castSucc
  · rfl

variable {x y z : P.VertexData (WittVector p A)}
  {g h : GaugeW p n E A} {a b : P.Baton p A}

lemma sends_one : Sends l x y 1 1 ↔ jetV l x = jetV l y := by
  simp only [Sends,received_one,one_mul,map_one,mul_one]

lemma jetV_mono (e : jetV l x = jetV l y) (h : k ≤ l) :
    jetV k x = jetV k y := by
  unfold jetV
  rw [← show (JetRing.lower h).comp JetRing.of = (JetRing.of (p := p) (R := A)) from
      RingHom.ext (JetRing.lower_of h)]
  exact congrArg (VertexData.map (JetRing.lower h)) e

namespace Sends

lemma mono (s : Sends l x y g a) (h : k ≤ l) : Sends k x y g a :=
  jetV_mono s h

lemma congr (s : Sends l x y g a) {x' y' : P.VertexData (WittVector p A)}
    (hx : jetV l x = jetV l x') (hy : jetV l y = jetV l y') : Sends l x' y' g a := by
  rw [Sends,map_mul,map_mul,← hx, ← hy, ← map_mul, ← map_mul]
  exact s

lemma mul (s : Sends l y z g a) (t : Sends l x y h b) : Sends l x z (g*h) (a*b) := by
  rw [Sends,received_mul,mul_assoc,map_mul,t, ← map_mul, ← mul_assoc,
    map_mul,s,← map_mul,mul_assoc,map_mul Actors.outgoing]

end Sends

open Gauge (trunc)

def pass (x y v : GaugeW p n E A) := y⁻¹ * v * x

lemma square_iff {x y v w : GaugeW p n E A} :
    trunc l (v*x) = trunc l (y*w) ↔ trunc l (pass x y v) = trunc l w := by
  rw [pass,mul_assoc,map_mul _ y⁻¹,map_inv,inv_mul_eq_iff_eq_mul,map_mul _ y w]

lemma sends_iff :
    Sends l x y g a ↔
      (∀ i, trunc l (pass (x.before i) (y.before i) (a.atPanel g i)) =
        trunc l (src (a.edge i))) ∧
      trunc l (pass x.last y.last (a.atV g (Fin.last _))) = trunc l a.close := by
  simp only [← square_iff]
  exact ⟨fun s => ⟨fun i => congrArg (fun u => u.1 i) s, congrArg Prod.snd s⟩,
    fun t => VertexData.ext t.1 t.2⟩

lemma trunc_mono {g h : GaugeW p n E A} (e : trunc l g = trunc l h) (k : m ≤ l) :
    trunc m g = trunc m h := by
  rw [← Gauge.lower_trunc k, ← Gauge.lower_trunc k h,e]

lemma pass_congr {g h : GaugeW p n E A} (x y) (e : trunc l g = trunc l h) :
    trunc l (pass x y g) = trunc l (pass x y h) := by
  simp only [pass,map_mul,e]

lemma trunc_top_inj : Function.Injective (trunc ⊤ (p:=p) (R:=A) (n:=n) (E:=E)) :=
  Gauge.map_injective JetRing.topEquiv.injective

lemma sends_exact : Sends ⊤ x y g a ↔ a.received g * x = y * Actors.outgoing a := by
  have i : Function.Injective (jetV ⊤ (p:=p) (A:=A) (P:=P)) :=
    fun _ _ e => VertexData.ext (fun j => trunc_top_inj (congrArg (fun u => u.1 j) e))
      (trunc_top_inj (congrArg Prod.snd e))
  exact i.eq_iff

lemma sends_act (a : P.Baton p A) (x)
    (F : GaugeW p n E A →* GaugeW p n E A) :
    Sends ⊤ x (Actors.act F a x) (F a.close) a := by
  rw [sends_exact,Actors.act,received_eq a _ a rfl F rfl,inv_mul_cancel_right]

lemma Sends.act (s : Sends l x y g a)
    (F : Gauge n E (JetRing p l A) →* Gauge n E (JetRing p l A))
    (hf : trunc l g = F (trunc l a.close)) :
    Actors.act F (jet l a) (jetV l x) = jetV l y := by
  have t (i) : trunc l (a.atV g i) = Actors.left F i (jet l a) := by
    cases i using Fin.cases
    · exact hf
    · rfl
  have e : jetV l (a.received g) = Actors.incoming F (jet l a) := by
    refine VertexData.ext ?_ (t (Fin.last _))
    rintro (i|i)
    · exact t i.castSucc
    · exact map_one (trunc l)
  rw [Actors.act,mul_inv_eq_iff_eq_mul,←e,← map_mul,s,map_mul]; rfl

variable {B : Type} [CommRing B]

def map (f : A →+* B) : P.Baton p A →* P.Baton p B :=
  Actors.map (WittVector.map f) (fun _ => map_natCast ..)

lemma Sends.map_exact (s : Sends ⊤ x y g a) (f : A →+* B) :
    Sends ⊤ (VertexData.map (WittVector.map f) x) (VertexData.map (WittVector.map f) y)
      (Gauge.map (WittVector.map f) g) (map f a) := by
  have t (i) : Gauge.map (WittVector.map f) (a.atV g i) =
      (map f a).atV (Gauge.map (WittVector.map f) g) i := by cases i using Fin.cases <;> rfl
  have e : VertexData.map (WittVector.map f) (a.received g) =
      (map f a).received (Gauge.map (WittVector.map f) g) := by
    refine VertexData.ext ?_ (t (Fin.last _))
    rintro (i|i)
    · exact t i.castSucc
    · exact map_one (Gauge.map _)
  rw [sends_exact, ← e, ← map_mul,sends_exact.mp s,map_mul]; rfl

/-- Recursion for constructing batons satisfying specified local constraints. -/
lemma generate (g : GaugeW p n E A)
    (G : P.Vertex → GaugeW p n E A → Prop)
    (Q : (i : P.Panel) → GaugeW p (P.size i) (P.Factors i) A →
      (P.step i).Edge (p : WittVector p A) → Prop)
    (Q' : GaugeW p n E A → GaugeW p n E A → Prop)
    (start : G 0 g)
    (step : ∀ (i : P.Leg) v, G i.castSucc v → ∃ e, Q (.inl i) v e ∧ G i.succ (dst e))
    (aux : ∀ j, ∃ e, Q (.inr j) 1 e)
    (last : ∀ v, G (Fin.last _) v → ∃ h, Q' v h) :
    ∃ a : P.Baton p A, (∀ i, Q i (a.atPanel g i) (a.edge i)) ∧
      Q' (a.atV g (Fin.last _)) a.close := by
  choose e he using step
  choose u hu using aux
  let vs : (i : P.Vertex) → {v // G i v} :=
    Fin.induction ⟨g,start⟩ fun i v => ⟨_,(he i v v.2).2⟩
  obtain ⟨h,hh⟩ := last _ (vs _).2
  let a : P.Baton p A :=
    ((fun
      | .inl i => e i _ (vs i.castSucc).2
      | .inr j => u j), h)
  have hv (i) : a.atV g i = vs i := by cases i using Fin.cases <;> rfl
  refine ⟨a,?_,by rw [hv]; exact hh⟩
  rintro (i|j)
  · rw [atPanel,hv]; exact (he i _ (vs _).2).1
  · exact hu j

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.Baton

/-!
# Precision of relay

An initial gauge and two full matrices determine any actor in the fork.
At finite precision, the loss is bounded by one per panel, independently
of trimming level. Existence of close forks is stable under perturbations,
also if one chooses a padding rule for each outgoing block.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile
open AG
open Step.Edge (src dst)

variable {p n : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {E : Type}
  {P : Profile n E} {l m k : ℕ∞}

namespace Baton
open Gauge (trunc)

variable [ZeroCast A p] [PerfectRing A p]

variable {s : Step n E} {u v : s.Edge (p : WittVector p A)}

lemma src_near {g : GaugeW p n E A} (h : trunc 1 (src u) = trunc 1 g) :
    ∃ v : s.Edge (p : WittVector p A), src v = g := by
  have hd (x : WittVector p A) : (p : WittVector p A) ∣ x ↔ JetRing.of (l:=1) x = 0 := by
    rw [← Nat.cast_one (R:=ℕ∞)]
    simpa only [pow_one] using (JetRing.of_eq_zero_iff_dvd 1 x).symm
  refine (Step.Edge.exists_src_iff _).mpr fun i => (hd _).mpr ?_
  exact (congrArg (fun z => Gauge.matrix z s.factor i.1.val i.2.val) h.symm).trans
    ((hd _).mp ((Step.Edge.exists_src_iff _).mp ⟨u,rfl⟩ i))

private lemma cancel_p {x y : WittVector p A}
    (h : JetRing.of (l:=m+1) ((p : WittVector p A) * x) = JetRing.of ((p : WittVector p A) * y)) :
    JetRing.of (l:=m) x = JetRing.of y := by
  rw [mul_comm, mul_comm (p : WittVector p A)] at h
  rw [JetRing.of_eq_iff] at *
  intro i hi
  specialize h (i+1) (by simpa using hi)
  rw [← pow_one (p : WittVector p A),← WittVector.digit_pow, ← WittVector.digit_pow,
    WittVector.digit_mul_pow_add, WittVector.digit_mul_pow_add] at h
  rw [← WittVector.digit_pow, ← WittVector.digit_pow,
    (powMulEquiv A (p ^ (i+1))).injective h]

lemma dst_near (h : trunc (m+1) (src u) = trunc (m+1) (src v)) :
    trunc m (dst u) = trunc m (dst v) := by
  apply Gauge.matrix_injective
  ext e i j : 2
  change JetRing.of (l:=m) (Gauge.matrix (dst u) e i j) =
    JetRing.of (Gauge.matrix (dst v) e i j)
  have eu := ((s.across_iff_entries).mp u.across e i j).1
  have ev := ((s.across_iff_entries).mp v.across e i j).1
  apply cancel_p
  by_cases hi : s.High e i
  · rw [ite_eq_left hi] at eu ev
    rw [eu,ev,map_mul,map_mul]
    exact congrArg (· * _) (congrArg (fun z => Gauge.matrix z e i j) h)
  · rw [ite_eq_right hi,one_mul] at eu ev
    rw [map_mul,map_mul,eu,ev,map_mul,map_mul]
    congr 2
    exact congrArg (fun z => Gauge.matrix z e i j) h

lemma edge_ext (h : src u = src v) : u = v := by
  exact Step.Edge.ext h (trunc_top_inj (dst_near (congrArg _ h)))

variable {x y z : P.VertexData (WittVector p A)}
  {g h : GaugeW p n E A} {a b : P.Baton p A}

omit [ZeroCast A p] [PerfectRing A p] in
private lemma src_prec (s : Sends l x y g a) (t : Sends l x y h b)
    (i : P.Panel) (hl : k ≤ l)
    (e : trunc k (a.atPanel g i) = trunc k (b.atPanel h i)) :
    trunc k (src (a.edge i)) = trunc k (src (b.edge i)) := by
  rw [←(sends_iff.mp (s.mono hl)).1, ←(sends_iff.mp (t.mono hl)).1]
  exact pass_congr _ _ e

lemma Sends.unique (s : Sends l x y g a) (t : Sends l x y h b)
    (hl : m + 1 + P.word.length ≤ l) (hh : trunc l g = trunc l h) :
    jet m a = jet m b := by
  have V (j : P.Vertex) {k : ℕ∞} (k' : k + j.val ≤ l) :
      trunc k (a.atV g j) = trunc k (b.atV h j) := by
    induction j using Fin.induction generalizing k with
    | zero => exact trunc_mono hh (le_self_add.trans k')
    | succ i ih =>
      have e : k+1+i.castSucc.val ≤ l := by simpa [add_right_comm k, ← add_assoc] using k'
      exact dst_near (src_prec s t (.inl i) (le_self_add.trans e) (ih e))
  have ml := le_self_add.trans (le_self_add.trans hl)
  refine Actors.ext ?_ ?_
  · intro i
    have V' : trunc (m+1) (a.atPanel g i) = trunc (m+1) (b.atPanel h i) := by
      cases i with
      | inl i => exact V i.castSucc ((add_le_add_right (Nat.cast_le.mpr i.isLt.le) _).trans hl)
      | inr _ => rfl
    have e := src_prec s t i (le_self_add.trans hl) V'
    exact Step.Edge.ext (trunc_mono e le_self_add) (dst_near e)
  · change trunc m a.close = trunc m b.close
    rw [←(sends_iff.mp (s.mono ml)).2, ←(sends_iff.mp (t.mono ml)).2]
    exact pass_congr _ _ (V _ ((add_le_add_left le_self_add _).trans hl))

abbrev Restriction (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :=
  ∀ {n : ℕ} {E : Type}, GaugeW p n E A → Prop

def Clipped (C : Restriction p A) (a : P.Baton p A) : Prop :=
  (∀ i, C (src (a.edge i))) ∧ C a.close

lemma Sends.clip_unique (s : Sends l x y g a) (t : Sends l x y g b)
    (C : Restriction p A)
    (hu : ∀ {n E} {z z' : GaugeW p n E A}, C z → C z' → trunc l z = trunc l z' → z = z')
    (ca : Clipped C a) (cb : Clipped C b) :
    a = b := by
  have E (i : P.Panel) (h : a.atPanel g i = b.atPanel g i) :
      a.edge i = b.edge i :=
    edge_ext (hu (ca.1 i) (cb.1 i) (src_prec s t i le_rfl (congrArg _ h)))
  have V (i) : a.atV g i = b.atV g i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact congrArg dst (E (.inl i) ih)
  refine Actors.ext (fun i => E i ?_) (hu ca.2 cb.2 ?_)
  · cases i with
    | inl i => exact V i.castSucc
    | inr => rfl
  · rw [←(sends_iff.mp s).2, ←(sends_iff.mp t).2,V]

lemma Sends.solve (s : Sends l x y g a) (hl : m + 1 + P.word.length ≤ l)
    (hi : l ≤ k) (C : Restriction p A)
    (hc : ∀ {n E} (z : GaugeW p n E A), ∃ z', C z' ∧ trunc k z = trunc k z') :
    ∃ b, Sends k x y g b ∧ Clipped C b ∧ jet m a = jet m b := by
  let G (j : P.Vertex) (v) := ∀ d : ℕ∞, d + j.val ≤ l → trunc d (a.atV g j) = trunc d v
  let Q (i : P.Panel) (v) (e : (P.step i).Edge (p : WittVector p A)) :=
    C (src e) ∧ trunc k (pass (x.before i) (y.before i) v) = trunc k (src e)
  let Q' (v w) := C w ∧ trunc k (pass x.last y.last v) = trunc k w
  have one_len : 1 + (P.word.length : ℕ∞) ≤ l :=
    (add_le_add_left le_add_self _).trans hl
  have e_src (i : P.Panel) (v z) (d : ℕ∞) (hd : d ≤ l)
      (h : trunc d (a.atPanel g i) = trunc d v)
      (hz : trunc k (pass (x.before i) (y.before i) v) = trunc k z) :
      trunc d (src (a.edge i)) = trunc d z := by
    rw [←(sends_iff.mp (s.mono hd)).1]
    exact (pass_congr _ _ h).trans (trunc_mono hz (hd.trans hi))
  have step (i : P.Panel) (v) (h : trunc 1 (a.atPanel g i) = trunc 1 v) : ∃ e, Q i v e := by
    obtain ⟨z,cz,hz⟩ := hc (pass (x.before i) (y.before i) v)
    obtain ⟨e,rfl⟩ := src_near (e_src i v z 1 (le_self_add.trans one_len) h hz)
    exact ⟨e,cz,hz⟩
  have leg : ∀ (i : P.Leg) v, G i.castSucc v → ∃ e, Q (.inl i) v e ∧ G i.succ (dst e) := by
    intro i v gv
    obtain ⟨e,he⟩ := step (.inl i) v (gv 1
      ((add_le_add_right (Nat.cast_le.mpr i.isLt.le) _).trans one_len))
    refine ⟨e,he,fun d hd => dst_near ?_⟩
    have k' : d+1+i.castSucc.val ≤ l := by simpa [add_right_comm d, ← add_assoc] using hd
    exact e_src (.inl i) v _ _ (le_self_add.trans k') (gv _ k') he.2
  obtain ⟨b,hb,hb'⟩ := generate g G Q Q' (fun _ _ => rfl) leg
    (fun j => step _ _ rfl) (fun _ _ => hc _)
  have t := sends_iff.mpr ⟨fun i => (hb i).2,hb'.2⟩
  exact ⟨b,t,⟨fun i => (hb i).1,hb'.1⟩,s.unique (t.mono hi) hl rfl⟩

lemma sends_near (s : jetV l x = jetV l y) (hl : m + 1 + P.word.length ≤ l) :
    ∃ a, Sends ⊤ x y 1 a ∧ trunc m a.close = 1 := by
  obtain ⟨a,t,_,e⟩ := (sends_one.mpr s).solve hl le_top (fun _ => True)
    (fun _ => ⟨_,trivial,rfl⟩)
  rw [map_one] at e
  exact ⟨a,t,congrArg Actors.close e.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.Baton
