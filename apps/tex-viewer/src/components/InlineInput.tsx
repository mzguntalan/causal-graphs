import { useEffect, useRef } from "react";

type Props = {
  readonly initial: string;
  readonly placeholder?: string;
  readonly onCommit: (value: string) => void;
  readonly onCancel: () => void;
};

/** Text input that commits on Enter and cancels on Escape / blur. */
const InlineInput = ({ initial, placeholder, onCommit, onCancel }: Props) => {
  const el = useRef<HTMLInputElement>(null);
  useEffect(() => {
    const input = el.current;
    if (!input) return;
    input.focus();
    input.setSelectionRange(0, initial.replace(/\.[^.]*$/, "").length); // select name, not extension
  }, [initial]);
  return (
    <input
      ref={el}
      className="inline-input"
      defaultValue={initial}
      placeholder={placeholder}
      onBlur={onCancel}
      onKeyDown={(e) => {
        if (e.key === "Enter") { const v = e.currentTarget.value.trim(); v ? onCommit(v) : onCancel(); }
        if (e.key === "Escape") onCancel();
      }}
    />
  );
};

export default InlineInput;
