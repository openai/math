module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart.Cabin
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart.Slots

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart

open scoped Ac

open ArithmeticIntersections Arith Walk Pleat

variable {A : Arith} [Compatible A]

theorem level {X : A.G} {L : Shell X} (h : L.bundle.Neutral) :
    Spread L.form := by
  refine ⟨(L.dawn_top 0).mpr ?_,(L.dawn_bot 1).mpr ?_⟩
  · exact L.bundle.slopeGE_of_neutral h
  · exact (L.bundle.slopeLE_of_neutral h).lt zero_lt_one

theorem Align.clear {X Y : A.G} {L : Shell X} {M : Shell Y} {e} (a : Align L M e)
    {x} (h : Clear L.form x) : Clear M.form (e.hom.push x) := by
  constructor
  · obtain ⟨_,_,_,s,u,rfl⟩ := h.src
    exact ⟨_,_,_,s,u.seq a.hom,Mor.range_seq ..⟩
  · obtain ⟨_,_,_,s,u,rfl⟩ := h.tgt
    refine ⟨_,_,_,s,a.inv.seq u,?_⟩
    rw [Mor.ker_seq]
    exact Sb.ext fun z => Mor.mem_pull.trans (e.mem_sub _ z).symm

namespace Slots

open CategoryTheory.Langlands

variable {r : A.Radix} {ι : Type} {p : ℕ} {q : Button r ι p}
  {Y : Type} (s : Slots q Y)

def harness : Harness A.N A.G (Mor s.E s.E) where
  f := A.nGen.seq (tLeft s.E)
  φ X := (tRight (A.nGen X)).endHom s.E
  natural a X Z g := by
    change s.E ◁ₐ A.nGen.map g ≫ₐ a ▷ₐ A.nGen Z = a ▷ₐ A.nGen X ≫ₐ s.E ◁ₐ A.nGen.map g
    simp [← tMap_seq]
  scales := by
    have h : A.nGen.Scales 1 := ⟨A.exact_nGen,fun X => by rw [one_mul];rfl,zero_le_one⟩
    exact ⟨_,mul_pos zero_lt_one s.pos,h.seq (tLeft_scales _)⟩

def shoe (X : A.N) : Shell (s.harness.f X) := s.car.tensor (Shell.ofN X)

theorem day (X : A.N) : (s.shoe X).bundle.Neutral :=
  s.neutral.tensor (A.neutral_ofN X)

theorem repress {X Z : A.N} (g : Mor X Z) :
    (s.shoe X).form.Integral (s.shoe Z).form (s.harness.f.map g) := by
  change (s.car.tensor _).form.Integral (s.car.tensor _).form (s.E ◁ₐ A.nGen.map g)
  rw [Shell.form_tensor,Shell.form_tensor]
  exact (Form.integral_aid _).tensor (onN g)

def bare : Bare s.harness.f where
  H X := (s.shoe X).form
  move := s.repress
  spread X := level (s.day X)
  exact := by obtain ⟨_,_,h⟩ := s.harness.scales; exact h.exact

variable (I : Type) [Finite I]

def floor (X : A.N) : Shell (copies I (s.harness.f X)) :=
  (s.shoe (copies I X)).move (s.harness.f.biproIso _)

theorem joins (X : A.N) : Joins (s.floor I X) (fun _ => s.shoe X) := by
  let e := s.harness.f.biproIso (fun _ : I => X)
  have a : Align _ (s.floor I X) e := Align.move (s.shoe _) _
  constructor
  · intro i
    rw [← AF.incl_biproIso_hom]
    exact (s.repress _).seq a.hom
  · intro i
    rw [← AF.biproIso_inv_proj]
    exact a.inv.seq (s.repress _)

abbrev Bill (ι : Type) (p m : ℕ) := Keys ι p ⊕ Fin (spanN m p + p + 1)

variable (q) {m : ℕ}

def parcel : Bill ι p m → Mor q.Vg q.Vg
  | .inl j => q.tooth j
  | .inr j => q.g.hom ^ (2^j.val : ℕ)

theorem parcel_comm (j : Bill ι p m) : Commute q.g.hom (parcel q j) := by
  cases j with
  | inl i => exact (q.comm i).symm
  | inr _ => exact (Commute.refl _).pow_right _

theorem parcel_fee (j : Bill ι p m) : Toll r.v q.W.form q.W.form (parcel q j) 1 := by
  cases j with
  | inl i => exact q.toll i
  | inr j =>
      refine Toll.free ?_ zero_le_one
      change q.W.form.Integral _ ((A.nGen.endHom _ _) ^ _)
      rw [← map_pow (A.nGen.endHom _)]
      exact onN _

variable {q}

def stock (m) : Sets s.plane (Mor s.E s.E) Y (Bill ι p m) where
  base := s.plane.val.toRingHom
  hit y j := s.put y (parcel q j)
  comm a y j := a.prop.2 _ (s.comm_put y (parcel_comm q j))
  other h _ _ := s.cross h _ _

def bite (X : A.N) (y : Y) (a) := s.harness.φ X (s.put y a)

theorem wrip (X : A.N) (y : Y) :
    Peel q.W (s.shoe X) (s.bite X y) :=
  (s.peel y).right _

variable {R : Type} [Finite R] [Fintype Y] (X : A.N)

def rig (a : Mor q.Vg q.Vg) : Mor (copies (Y × R) (s.harness.f X)) (copies (Y × R) (s.harness.f X)) :=
  bipro.map fun i => s.bite X i.1 a

theorem peels : Peel q.W (s.floor (Y × R) X) (s.rig X) :=
  Peel.assemble r.v (s.joins _ X) (fun i => s.wrip X i.1)

theorem rig_pow (a) (n : ℕ) : s.rig (R:=R) X a ^ n = s.rig X (a^n) := by
  induction n with
  | zero => simp only [rig,bite,pow_zero,map_one]; simp [Mor.one_def]
  | succ _ ih =>
      rw [pow_succ,pow_succ,ih]
      simp only [rig,bite,map_mul]
      simp only [Mor.mul_def]
      refine bipro.ext_in fun i => ?_
      rw [Mor.seq_assoc,bipro.map_proj,bipro.map_proj_seq,bipro.map_proj]

theorem cabin (m) : Cabin r (s.stock m) s.harness X (s.floor (Y × R) X).form where
  spread := level ((s.day _).reframe _)
  clear F i := (Align.move (s.shoe _) _).clear (s.bare.clear _ (F.ge i))
  grid M := by
    refine (Toll.zero (v:=r.v)).mp ((s.joins _ X).by_entries (fun i k => ?_))
    rw [Grid.op,bipro.entry_matrix]
    exact right_fee (Shell.ofN X) (Toll.zero.mpr (M k i).prop.1)
  hit j := (s.peels X).toll (parcel_fee q j)

variable [A.Complete] [Nonempty Y] {B w : ℕ} {a : ℤ}

include s in
theorem plays [Finite ι]
    (bound : PointerBound.{0}) (av : Available A.N A.G B m)
    (hy : Nat.card Y = 2^(spanN m p))
    (hw : 0 < w) (bill : Nat.card (Bill ι p m) ≤ 2^w)
    (price : ((B * (spanN m p + 1) : ℕ) : ℤ) ≤ lag p)
    (cost : Cabin.fee B w + Cabin.fee B w ≤ a*p) :
    q.Plays m a := by
  obtain ⟨R,_,_,gap,u,b,X,n,F,Z,wk,roll⟩ :=
    av hy hw bill (s.stock m) s.harness s.letter s.sep
  obtain ⟨Y',L,e,match_,eq⟩ := s.peels (R:=R) X
  let W := (q.W.tensor L).move e
  let d := wind (R:=R) (s.stock m) s.harness s.letter X
  have spin : d.hom = s.rig X q.g.hom := rfl
  have powers (j) (hj : j ≤ spanN m p + p) :
      ∃ k, d.hom ^ (2^j : ℕ) = step (s.stock m) s.harness X k :=
    ⟨.inr ⟨j,by omega⟩, by rw [spin,rig_pow]; rfl⟩
  have base : Kin r.v W.form (s.floor (Y × R) X).form := by
    rw [← match_.agree]; exact Kin.refl
  obtain ⟨booth,clean⟩ := (s.cabin X m).booth roll s.letter bound wk price powers base
  exact ⟨_,_,L,e,d,(fun j => s.rig X (q.tooth j)),eq _,(fun _ => eq _),
    _,by unfold Cabin.fee; positivity,cost,booth,fun j => clean (.inl j)⟩

end Slots

private theorem keys (ι : Type) [Fintype ι] (p : ℕ) :
    Nat.card (Keys ι p) ≤ (2*(Fintype.card ι+1)*256)^p := by
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,mul_pow]
  unfold boom
  apply Nat.mul_le_mul_right
  rw [Fintype.card_sigma,mul_pow]
  refine le_trans (Finset.sum_le_sum (g := fun _ => (Fintype.card ι+1)^p) fun i _ => ?_) ?_
  · rw [Fintype.card_fun,Fintype.card_fin]
    gcongr <;> omega
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self

private theorem range (m b : ℕ) :
    ∀ᶠ p in Filter.atTop, b * (spanN m p + p + 1) ≤ 4^p := by
  let c := (m+2)*m^4
  filter_upwards [Filter.eventually_ge_atTop (b*(c+1))] with p hp
  have lo : p+1 ≤ 2^p := Nat.lt_two_pow_self
  calc
    _ ≤ b * (c * 2^p + 2^p) := by
      rw [add_assoc]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left lo _)
    _ = b*(c+1) * 2^p := by ring
    _ ≤ 2^p * 2^p := Nat.mul_le_mul_right _ (by omega)
    _ = 4^p := (mul_pow _ _ _).symm

private theorem bill (ι : Type) [Fintype ι] (m : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ p in Filter.atTop, Nat.card (Slots.Bill ι p m) ≤ 2^(C*p) := by
  let K := 2*(Fintype.card ι+1)*256
  have h : 4 ≤ K := by unfold K; omega
  refine ⟨2*K, by omega,?_⟩
  filter_upwards [range m 1, Filter.eventually_ge_atTop 1] with p hp h1
  rw [one_mul] at hp
  rw [Nat.card_sum,Nat.card_fin]
  calc
    _ ≤ K^p + K^p := Nat.add_le_add (keys ..) (hp.trans (Nat.pow_le_pow_left h _))
    _ ≤ (2*K)^p := by
      rw [← two_mul,mul_pow 2 K]
      exact Nat.mul_le_mul_right _ (by have := Nat.lt_two_pow_self (n:=p); omega)
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

/-- The slots toll problem, by compiling mixed gate instructions to
rational requests, modifying flags, and taking a root-pointer. -/
theorem tollways [A.Complete] (seed : HasSeed A.N)
    (grid : PointerGrid) (bound : PointerBound.{0})
    (r : A.Radix) (ι : Type) [Finite ι] :
    Tollways r ι := by
  let := Fintype.ofFinite ι
  obtain ⟨B,m,av⟩ := available (D:=A.G) seed grid
  obtain ⟨C,hC,large⟩ := bill ι m
  refine ⟨m, 2*(B*C+1), by positivity,?_⟩
  filter_upwards [large, range m B, Filter.eventually_gt_atTop 0] with p size le hp
  intro q
  obtain ⟨s⟩ := slots q (2^(spanN m p))
  refine s.plays bound av (Nat.card_fin _) (Nat.mul_pos hC hp) size ?_ ?_
  · unfold lag
    exact_mod_cast le_trans (Nat.mul_le_mul_left B (by omega)) le
  · unfold Cabin.fee
    push_cast
    linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart
