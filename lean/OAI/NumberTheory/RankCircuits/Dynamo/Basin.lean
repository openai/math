/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Precision
public import OAI.NumberTheory.RankCircuits.Dynamo.Bay

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Bay

@[internal] def ht (a : Bay) := hval a.level
@[internal] def mass (a : Bay) := a.root.len + a.ht

@[internal] def span (a b : Bay) : ℝˢ := (b.mass : ℝˢ) - a.mass

@[internal] def After (a b : Bay) : Prop :=
  a.root.Prefix b.root ∧ a.ht ≤ b.ht

def Basin (a : Bay) (i : ℕ) (b : Bay) : Prop :=
  a.After b ∧ a.span b ≤ chip i

def Step (a b : Bay) : Prop :=
  (b.root = a.root ∧ b.ht = a.ht + 1) ∨
  (∃ c, b.root = a.root.snoc c ∧ b.level = a.level)

@[legal] theorem legal_basin (i : ℕ) : Legal (fun a b => Basin a i b) := by
  unfold Basin; legal

theorem basin_self (a i) : Basin a i a :=
  ⟨⟨Hist.refl _,le_rfl⟩, by xrtrop unfold [span]⟩

@[simp] theorem ht_mk (h i) : (mk h i).ht = hval i := by standardize; rfl

theorem run_edge (h c i) : (mk h i).Step (mk (h.snoc c) i) := Or.inr ⟨c,by simp⟩

variable {a b d : Bay} {i j : ℕ}

theorem rise_edge {l l' : Level} (h) (e : hval l' = hval l + 1) :
    (mk h l).Step (mk h l') := Or.inl (by simpa)

theorem After.trans (x : a.After b) (y : b.After d) : a.After d :=
  ⟨x.1.trans y.1,x.2.trans y.2⟩


theorem After.span_nn (x : a.After b) : 0 ≤ a.span b := by
  xrtrop +cash [x.1.len_le,x.2] unfold [span,mass]

theorem Step.span_eq (s : a.Step b) : a.span b = 1 := by
  unfold span mass
  rcases s with ⟨e,f⟩|⟨c,e,f⟩
  · rw [e,f]
    xrtrop +cash
  rw [e,Hist.len_snoc,ht,f]
  xrtrop +cash unfold [ht]

theorem Basin.parent (x : a.Basin i b) (ne : b ≠ a) :
    ∃ d, a.Basin i d ∧ d.Step b := by
  suffices ∃ d, a.After d ∧ d.Step b by
    obtain ⟨d,y,s⟩ := this
    exact ⟨d,⟨y,by cash [x.2,s.span_eq] unfold [span]⟩,s⟩
  obtain ⟨p,t⟩ := x.1
  rcases t.lt_or_eq with t|t
  · have : ∃ l : Level, b.ht = hval l + 1 := by
      standardize with t
      exact ⟨⟨b.2.val - 1, by omega⟩, by simp; omega⟩
    obtain ⟨l,e⟩ := this
    exact ⟨mk b.root l,⟨by simpa,by rw [ht_mk]; xrtrop +cash⟩,Or.inl (by simpa)⟩
  rcases p.len_le.lt_or_eq with k|k
  · let n := b.root.len - 1
    have e : n+1 = b.root.len := by unfold n; standardize with k; omega
    obtain ⟨c,z⟩ := b.root.take_succ (n:=n) (by xrtrop +cash)
    rw [e,Hist.take_len] at z

    exact ⟨mk (b.root.take n) b.level,
      ⟨by rw [root_mk]; exact p.before_take (by xrtrop +cash), by simpa [ht] using t.le⟩,
      Or.inr ⟨c,by simpa⟩⟩
  have f := p.of_length k
  exfalso
  apply ne
  standardize with t f; exact (Prod.ext f (Fin.ext t)).symm

theorem Basin.mono (x : a.Basin i b) (g : i < j) : a.Basin j b :=
  ⟨x.1, by xrtrop [x.2,chip_gap g]⟩

/-- Cursor fee (span within basin). -/
def fee (a : Bay) (i : ℕ) (b : Bay) :=
  topS.res' (min (chip i) (max 0 (a.span b))) (by trop)

@[legal] theorem legal_fee (i : ℕ) : Legal (fun a b => fee a i b) := by
  unfold fee
  legal

theorem Basin.fee_eq (x : a.Basin i b) : a.fee i b = ρ (a.span b) := by
  rw [fee,Scale.res',max_eq_right x.1.span_nn,min_eq_right x.2]

end Bay
end OAI.NumberTheory.RankCircuits.Dynamo
