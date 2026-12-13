import D2ChordTables

/-!
# Trimming an interval at the two pieces of a band

An exterior endpoint stays fixed. A contact moves up to its boundary
port on the side of the other endpoint. Strictly exterior queries retain
the same membership in the open interval in either orientation.
-/

open Set
open scoped unitInterval

namespace Db666.D2Geometry

def TrimEnd (h : I → ℝ) (r : ℝ) (u v t : I) : Prop :=
  (r < h u ∧ t = u) ∨
    ∃ a b, Piece h r u a b ∧ t ∈ Icc a b ∧ h t = r ∧ BetweenContacts u t v

structure Trimmed (h : I → ℝ) (r : ℝ) (u v t w : I) : Prop where
  left : TrimEnd h r u v t
  right : TrimEnd h r v u w
  left_mem : t ∈ uIcc u v
  right_mem : w ∈ uIcc u v
  order : t < w ↔ u < v
  ne : t ≠ w
  outside : ∀ z ∈ uIcc t w, r ≤ h z
  strict : ∀ z, BetweenContacts t z w → r < h z
  between : ∀ z, r < h z → (BetweenContacts u z v ↔ BetweenContacts t z w)

variable {h : I → ℝ} {r : ℝ} {x y a b l d u v t w : I}

theorem TrimEnd.fixed (e : TrimEnd h r u v t) (out : r < h u) : t = u := by
  rcases e with eq | ⟨_,_,p,_⟩
  · exact eq.2
  · exact (out.not_ge (p.inside u ⟨p.before,p.after⟩)).elim

theorem TrimEnd.port (e : TrimEnd h r u v t) (low : h u ≤ r) :
    ∃ a b, Piece h r u a b ∧ t ∈ Icc a b ∧ h t = r ∧ BetweenContacts u t v :=
  e.resolve_left fun bad => bad.1.not_ge low

theorem TrimEnd.level (e : TrimEnd h r u v t) : r ≤ h t := by
  rcases e with ⟨out,rfl⟩ | ⟨_,_,_,_,eq,_⟩
  · exact out.le
  · exact eq.ge

private theorem reverse_between : BetweenContacts u t v ↔ BetweenContacts v t u := or_comm

theorem Trimmed.swap (p : Trimmed h r u v t w) : Trimmed h r v u w t := by
  refine ⟨p.right, p.left, ?_, ?_, ?_, p.ne.symm, ?_, ?_, ?_⟩
  · rw [uIcc_comm]; exact p.right_mem
  · rw [uIcc_comm]; exact p.left_mem
  · have order := p.order
    have ne := p.ne
    have mem := p.left_mem
    have mem' := p.right_mem
    have dist : u ≠ v := by
      rintro rfl
      simp only [uIcc_self, mem_singleton_iff] at mem mem'
      exact ne (mem.trans mem'.symm)
    grind
  · rw [uIcc_comm]; exact p.outside
  · exact fun z hz => p.strict z (reverse_between.mp hz)
  · exact fun z out => reverse_between.trans ((p.between z out).trans reverse_between)

private theorem increasing (two : Two h r x y a b l d) (uv : u < v)
    (hu : u = x ∨ u = y ∨ r < h u) (hv : v = x ∨ v = y ∨ r < h v)
    (hx : ¬ BetweenContacts u x v) (hy : ¬ BetweenContacts u y v) :
    ∃ t w, Trimmed h r u v t w := by
  obtain ⟨t, st⟩ : ∃ t, (u = x ∧ t = b) ∨ (u = y ∧ t = d) ∨ (r < h u ∧ t = u) := by
    rcases hu with h | h | h
    · exact ⟨b,.inl ⟨h,rfl⟩⟩
    · exact ⟨d,.inr (.inl ⟨h,rfl⟩)⟩
    · exact ⟨u,.inr (.inr ⟨h,rfl⟩)⟩
  obtain ⟨w, en⟩ : ∃ w, (v = x ∧ w = a) ∨ (v = y ∧ w = l) ∨ (r < h v ∧ w = v) := by
    rcases hv with h | h | h
    · exact ⟨a,.inl ⟨h,rfl⟩⟩
    · exact ⟨l,.inr (.inl ⟨h,rfl⟩)⟩
    · exact ⟨v,.inr (.inr ⟨h,rfl⟩)⟩
  have ax := two.first.before
  have xb := two.first.after
  have ly := two.second.before
  have yd := two.second.after
  have sep := two.gap.imp Gap.lt Gap.lt
  have outU := two.outside_iff u
  have outV := two.outside_iff v
  have ut : u ≤ t := by grind
  have wv : w ≤ v := by grind
  have tw : t < w := by grind
  have tv := tw.trans_le wv
  have uw := ut.trans_lt tw
  have left : TrimEnd h r u v t := by
    have ext := uv.trans_le unitInterval.le_one'
    rcases st with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | fixed
    · obtain ⟨lt,_,eq⟩ := two.first.outgoing ext
      exact .inr ⟨_,_,two.first,⟨ax.trans xb,le_rfl⟩,eq,.inl ⟨lt,tv⟩⟩
    · obtain ⟨lt,_,eq⟩ := two.second.outgoing ext
      exact .inr ⟨_,_,two.second,⟨ly.trans yd,le_rfl⟩,eq,.inl ⟨lt,tv⟩⟩
    · exact .inl fixed
  have right : TrimEnd h r v u w := by
    have ext := unitInterval.nonneg'.trans_lt uv
    rcases en with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | fixed
    · obtain ⟨_,lt,eq⟩ := two.first.incoming ext
      exact .inr ⟨_,_,two.first,⟨le_rfl,ax.trans xb⟩,eq,.inr ⟨uw,lt⟩⟩
    · obtain ⟨_,lt,eq⟩ := two.second.incoming ext
      exact .inr ⟨_,_,two.second,⟨le_rfl,ly.trans yd⟩,eq,.inr ⟨uw,lt⟩⟩
    · exact .inl fixed
  have outside (z : I) (hz : BetweenContacts t z w) : r < h z := by
    rw [two.outside_iff]
    grind [BetweenContacts]
  refine ⟨t,w,left,right,?_,?_,iff_of_true tw uv,tw.ne,?_,outside,?_⟩
  · rw [uIcc_of_le uv.le]; exact ⟨ut,tv.le⟩
  · rw [uIcc_of_le uv.le]; exact ⟨uw.le,wv⟩
  · rw [uIcc_of_le tw.le]
    rintro z ⟨lo,hi⟩
    rcases lo.eq_or_lt with rfl | lt
    · exact left.level
    rcases hi.eq_or_lt with rfl | gt
    · exact right.level
    exact (outside z (.inl ⟨lt,gt⟩)).le
  · intro z out
    rw [two.outside_iff] at out
    clear hu hv hx hy sep outU outV left right outside
    unfold BetweenContacts
    grind

theorem Two.trim (two : Two h r x y a b l d) (ne : u ≠ v)
    (hu : u = x ∨ u = y ∨ r < h u) (hv : v = x ∨ v = y ∨ r < h v)
    (hx : ¬ BetweenContacts u x v) (hy : ¬ BetweenContacts u y v) :
    ∃ t w, Trimmed h r u v t w := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact increasing two lt hu hv hx hy
  obtain ⟨w,t,res⟩ := increasing two gt hv hu
    (mt reverse_between.mp hx) (mt reverse_between.mp hy)
  exact ⟨t,w,res.swap⟩

end Db666.D2Geometry
