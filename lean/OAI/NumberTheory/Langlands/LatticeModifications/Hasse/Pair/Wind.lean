module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Fit

/-! # Block transport matrix -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
open AG _root_.OAI.NumberTheory.Langlands.Witt Lat _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {b n D : ℕ}
    {A B : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
    [CommRing B] [ZeroCast B p] [PerfectRing B p]
    {x : Pair p D n A} {s : Sig b n}

variable {g : x.Graph s} {f : MatUnit n A} {h : s.Stable} {a : s.Jump}
open Graph
open scoped Matrix

def digits (f : MatUnit n A) (a : s.Jump) :
    (Lat.std p n A).sub →ₛₗ[constantCoeff (p:=p) (R:=A)] (a.Block → A) where
  toFun v i := coord f v i
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma digits_col (i : a.Block) :
    digits f a (col (p:=p) f i) = Pi.single i 1 := by
  ext j
  change coord _ _ _ = _
  simp [coord_col,Pi.single_apply,Subtype.val_inj]

lemma digits_mul (z : MatUnit n A) (i : Fin n) :
    digits f a (col (p:=p) (f*z) i) = fun j : a.Block => z.val j i :=
  funext fun _ => congrFun (coord_mul ..) _

lemma Graph.Tour.last {v w} (t : g.Tour h s.turns a v w) :
    w ∈ (g.R a.hi).sub := by simpa only [dest_turns] using t.tgt

lemma Fit.low (hf : Fit g f) (hx : x.M = Lat.std p n A)
    {v : (Lat.std p n A).sub} (hv : v.val ∈ (g.R a.hi).sub) :
    v.val ∈ (g.R a.lo).sub ↔ digits f a v = 0 := by
  rw [hf.criterion hx] at *
  refine ⟨fun k => funext fun j => k _ j.property.1, ?_⟩
  intro k i hi
  rcases lt_or_ge i.val (s.rank a.hi) with u|u
  · exact congrFun k ⟨i,hi,u⟩
  · exact hv _ u


def Flow (g : x.Graph s) (f : MatUnit n A) (h : s.Stable) (a : s.Jump)
    (u v : a.Block → A) : Prop :=
  ∃ i j : (Lat.std p n A).sub, g.Tour h s.turns a i.val j.val ∧
    digits f a i = u ∧ digits f a j = v

namespace Flow

variable {u u' v v' : a.Block → A}

lemma add (t : Flow g f h a u v) (t' : Flow g f h a u' v') :
    Flow g f h a (u+u') (v+v') := by
  obtain ⟨i,j,t,rfl,rfl⟩ := t
  obtain ⟨i',j',t',rfl,rfl⟩ := t'
  exact ⟨i+i',j+j',t.add t',map_add ..,map_add ..⟩

lemma sum {I : Type} (S : Finset I) (F G : I → a.Block → A)
    (t : ∀ i, Flow g f h a (F i) (G i)) :
    Flow g f h a (∑ i ∈ S, F i) (∑ i ∈ S, G i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨0,0,Tour.zero ..,map_zero _,map_zero _⟩
  | @insert i _ hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (t i).add ih

private lemma pf_pow (r : ℕ) (c : A) : pfrobPow A p r c = c ^ (p ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.cast_succ,pfrobPow_succ,ih,pfrob_apply,pow_succ p,pow_mul]


lemma smul (t : Flow g f h a u v) (c : A) :
    Flow g f h a (c • u) (c ^ (p ^ (D*s.turns)) • v) := by
  obtain ⟨i,j,t,rfl,rfl⟩ := t
  refine ⟨teichmuller p c • i,
    WittVector.map (pfrobPow A p ((D*s.turns:ℕ):ℤ)) (teichmuller p c) • j,t.smul (teichmuller p c), ?_, ?_⟩
  · simp
  · rw [← pf_pow]; simp

lemma unique (t : Flow g f h a u v) (t' : Flow g f h a u v')
    (hf : Fit g f) (hg : g.Full) (hx : x.M = Lat.std p n A) : v = v' := by
  obtain ⟨i,j,l,rfl,rfl⟩ := t
  obtain ⟨i',j',l',e,rfl⟩ := t'
  have k : g.Tour h s.turns a (i-i').val (j-j').val := l.sub l'
  rw [← sub_eq_zero,← _root_.map_sub,← hf.low hx k.last]
  have u := k.low hg ((hf.low hx k.src).mpr (by rw [_root_.map_sub,e,sub_self]))
  rwa [dest_turns] at u

lemma change (t : Flow g f h a u v) (φ : A →+* B) :
    Flow (g.map φ) (MatUnit.map φ f) h a (φ ∘ u) (φ ∘ v) := by
  obtain ⟨i,j,t,rfl,rfl⟩ := t
  exact ⟨changeStd φ i,changeStd φ j,t.map φ,
    funext fun _ => congrFun (coord_map ..) _,funext fun _ => congrFun (coord_map ..) _⟩

end Flow


def Wind (g : x.Graph s) (f : MatUnit n A) (h : s.Stable) (a : s.Jump)
    (M : Matrix a.Block a.Block A) : Prop :=
  ∀ i, Flow g f h a (Pi.single i 1) (fun j => M j i)

lemma Fit.wind (hf : Fit g f) (hg : g.Full) (hx : x.M = Lat.std p n A) (h : s.Stable) (a) :
    ∃ M, Wind g f h a M := by
  choose v hv using fun i : a.Block => hg.tour h s.turns a (hf _ _ i.property.2)
  let w (i) : (Lat.std p n A).sub := ⟨v i,g.std_of hx (hv i).last⟩
  exact ⟨Matrix.of fun j i => digits f a (w i) j,
    fun i => ⟨col f _, w i, hv i, digits_col _,rfl⟩⟩

lemma Ringing.wind (hf : Ringing g f) (h : s.Stable) (a) : Wind g f h a 1 := by
  intro i
  exact ⟨col f _,col f _,hf h _ _ i.property,digits_col _,by
    rw [digits_col]; ext; simp [Pi.single_apply,Matrix.one_apply]⟩

namespace Wind

variable {M : Matrix a.Block a.Block A}

lemma flow (w : Wind g f h a M) (v) :
    Flow g f h a v (M *ᵥ fun i => v i ^ (p ^ (D * s.turns))) := by
  convert Flow.sum Finset.univ _ _ (fun i => (w i).smul (v i)) using 1

  · ext; simp [Pi.single_apply]
  · ext; simp [Matrix.mulVec,dotProduct,mul_comm]

lemma change (w : Wind g f h a M) (φ : A →+* B) :
    Wind (g.map φ) (MatUnit.map φ f) h a (M.map φ) := by
  intro i
  have k := (w i).change φ
  rw [show φ ∘ Pi.single i 1 = Pi.single i 1 by ext j; by_cases j = i <;> simp [*]] at k
  exact k

lemma unit (w : Wind g f h a M) (hf : Fit g f) (hg : g.Full)
    (hx : x.M = Lat.std p n A) : IsUnit M := by
  have hit (i : a.Block) : ∃ u, M *ᵥ u = Pi.single i 1 := by
    obtain ⟨v,t⟩ := Tour.onto (h:=h) (a:=a) (r:=s.turns) hg (w:=(col f i).val)
      (by rw [dest_turns]; exact hf _ _ i.property.2)
    exact ⟨_, (w.flow (digits f a ⟨v,g.std_of hx t.src⟩)).unique
      ⟨_,col f _,t,rfl,digits_col i⟩ hf hg hx⟩
  choose u hu using hit
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  intro y
  refine ⟨∑ i, y i • u i, ?_⟩
  ext; simp [Matrix.mulVec_sum,Matrix.mulVec_smul,hu,Pi.single_apply]


lemma fixed (w : Wind g f h a M) (hf : Fit g f) (hg : g.Full)
    (hx : x.M = Lat.std p n A) (v : (Lat.std p n A).sub)
    (hv : v.val ∈ (g.R a.hi).sub) :
    g.Tour h s.turns a v.val v.val ↔
    (M *ᵥ fun i => digits f a v i ^ (p ^ (D * s.turns))) = digits f a v := by
  have k := w.flow (digits f a v)
  refine ⟨fun t => k.unique ⟨v,v,t,rfl,rfl⟩ hf hg hx, ?_⟩
  intro e
  rw [e] at k
  obtain ⟨i,j,t,ei,ej⟩ := k
  have low {u : (Lat.std p n A).sub} (hu : u.val ∈ (g.R a.hi).sub)
      (eu : digits f a u = digits f a v) : (v-u).val ∈ (g.R a.lo).sub :=
    (hf.low hx (Submodule.sub_mem _ hv hu)).mpr (by rw [_root_.map_sub,eu,sub_self])
  exact t.congr (low t.src ei) (by rw [dest_turns]; exact low t.last ej)

end Wind


lemma Fit.ring_mul (hf : Fit g f) (hg : g.Full)
    (hx : x.M = Lat.std p n A)
    {m : ∀ a : s.Jump, Matrix a.Block a.Block A}
    (w : ∀ a, Wind g f h a (m a)) (z : MatUnit n A) :
    Ringing g (f*z) ↔ s.Upper z ∧
      ∀ a, ∀ i : a.Block,
        (m a *ᵥ fun j : a.Block => z.val j i ^ (p ^ (D * s.turns))) =
          fun j : a.Block => z.val j i := by
  rw [← hf.mul hx]
  constructor
  · intro k
    refine ⟨k.fit h, fun a i => ?_⟩
    have e := ((w a).fixed hf hg hx (col (f*z) i) (k.fit h _ _ i.property.2)).mp
      (k h a _ i.property)
    rwa [digits_mul] at e
  · rintro ⟨k,e⟩ _ a i hi
    refine ((w a).fixed hf hg hx (col (f*z) i) (k _ _ hi.2)).mpr ?_
    rw [digits_mul]
    exact e _ ⟨i,hi⟩

lemma Ringing.mul (k : Ringing g f) (hg : g.Full)
    (hx : x.M = Lat.std p n A) (h : s.Stable) (z : MatUnit n A) :
    Ringing g (f*z) ↔ s.Roof p D z := by
  rw [(k.fit h).ring_mul hg hx (k.wind h)]
  simp only [Matrix.one_mulVec,Sig.Roof]
  apply and_congr_right
  intro _
  exact ⟨fun e a i j hi hj => congrFun (e a ⟨j,hj⟩) ⟨i,hi⟩,
    fun e a i => funext fun j => e a _ _ j.property i.property⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
